cask "cvc5" do
  arch arm: "arm64", intel: "x86_64"
  os macos: "macOS", linux: "Linux"

  version "1.5.0"
  sha256 arm:          "6958a0816f2dffda05ba1fa576e4614fceeaf58651132c5e5100860f304694de",
         intel:        "5eafe31654d60024bc8c125241a21ed815acffcf996cbadb894530773e9637c1",
         arm64_linux:  "c45433d352b5ca1af8ccbccd222cc2e2fa4e7b0d83a7a86372e02e2d49883f7e",
         x86_64_linux: "1627d6a1debbb64d1f7ae3659233d8e14e1ac53db22c1f4e5663da8972ddd6a6"

  url "https://github.com/cvc5/cvc5/releases/download/cvc5-#{version}/cvc5-#{os}-#{arch}-static.zip"
  name "cvc5"
  desc "Automatic theorem prover for Satisfiability Modulo Theories (SMT) problems"
  homepage "https://cvc5.github.io/"

  # Use GitHub releases to check for new versions
  livecheck do
    url :url
    strategy :github_latest
    regex(/^cvc5-(\d+(?:\.\d+)+)$/i)
  end

  binary "cvc5-#{os}-#{arch}-static/bin/cvc5"

  postflight_steps do
    on_macos do
      run "/usr/bin/xattr",
          args: ["-d", "com.apple.quarantine", "{{HOMEBREW_PREFIX}}/bin/cvc5"]
    end
  end

  caveats do
    license "https://github.com/cvc5/cvc5/blob/main/COPYING"
  end
end
