-- Prove2me | Theorems.hex_6d.hex_75.Thm_RecoveryStorage3SUM_PR_out_fits
-- name    : RecoveryStorage3SUM.PR.out_fits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:11.672351+00:00
-- url     : https://prove2.me/theorems/6d7581cd-fbe0-4d1d-8556-85338473f2d4
-- title:
--   The stored layout fits in the address space
-- statement:
--   This lemma is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Every well-formed stored word list has length and entries representable at the chosen word width.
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

/-- **[pure, arithmetic]** every well-formed stored list fits (via `space` at `b = 1`). -/
theorem out_fits (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H kp : ℕ) : ∃ b₂, ∀ b, b₂ ≤ b → ∀ (as bs : List ℤ), LegalInput H kp as.length as bs →
      ∀ st, WFStored cfg as bs st →
        ((RecoveryStorage3SUM.Variant.storedWords cfg as bs st).length + 2) * wordWidth b as.length <
          2 ^ (wordWidth b as.length - 2) := by sorry

end RecoveryStorage3SUM.PR
