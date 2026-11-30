-- Prove2me | Theorems.hex_ce.hex_c5.Thm_RecoveryStorage3SUM_PR_ph_parse
-- name    : RecoveryStorage3SUM.PR.ph_parse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:35.337496+00:00
-- url     : https://prove2.me/theorems/cec5de29-7bf9-53ea-8930-c636e23ed779
-- title:
--   Preprocessing phase: input parsing
-- statement:
--   This phase is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Copy the input words into arrays, compute the word width and the brute-force flag.
--
--   **Form.** For the static data of the construction there is host code in the verified structured language, depending only on that static data, such that from every memory state satisfying the invariant of the preceding phases it runs to a state satisfying the invariant of this phase, within a constant times the phase's cost shape. The code is coin-free unless the phase draws the coins of the sampler, in which case its coin draws are exactly the sampler's.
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

/-- P0: copy input to `AS`, `BS`; `N`, `WH = b·lg n`, brute flag. -/
theorem ph_parse (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    Runs X.E ph (St.init (loadWords X.w (prepInput X.as X.bs))) 0 (κ * X.sh0)
      (fun A c => X.S_in A ∧ X.ExtInit A ∧ c = 0) := by sorry

end RecoveryStorage3SUM.PR
