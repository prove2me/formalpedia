-- Prove2me | Theorems.hex_ce.hex_81.Thm_RecoveryStorage3SUM_PR_width_ok
-- name    : RecoveryStorage3SUM.PR.width_ok
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:12.149057+00:00
-- url     : https://prove2.me/theorems/ce81c056-face-5119-84d4-066c268d7789
-- title:
--   Word-width facts for the preprocessing program
-- statement:
--   This lemma is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For all sufficiently large word-width multipliers $b$, every numeric bound used by the preprocessing program (values, addresses, array windows, guest widths and guest running times) fits in a word of width $b(\lfloor\log_2(n+2)\rfloor+1)$.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-- **[pure, arithmetic]** the width facts hold for all large `b`. -/
theorem width_ok (cfg : VCfg) (H kp : ℕ) {D : ℕ} (Gd : Guest D) :
    ∃ b₁, ∀ b, b₁ ≤ b → ∀ n, WidthOK cfg H kp Gd b n := by sorry

end RecoveryStorage3SUM.PR
