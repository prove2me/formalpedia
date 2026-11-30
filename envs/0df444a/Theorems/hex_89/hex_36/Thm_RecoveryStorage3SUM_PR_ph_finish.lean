-- Prove2me | Theorems.hex_89.hex_36.Thm_RecoveryStorage3SUM_PR_ph_finish
-- name    : RecoveryStorage3SUM.PR.ph_finish
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.726895+00:00
-- url     : https://prove2.me/theorems/89368d37-b684-423c-adbd-0dc1888430b1
-- title:
--   Preprocessing phase: stored length
-- statement:
--   This phase is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Write the bit length of the stored string into cell $0$.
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

/-- P10: cell 0 := `(WP - 1)·WH`. -/
theorem ph_finish (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    ∀ (ws : List ℤ) (A : St X.w) c, VI A vWH X.w → VI A vWP (1 + ws.length : ℕ) → EL A 1 ws →
    (ws.length + 2) * X.w < 2 ^ (X.w - 2) →
    Runs X.E ph A c κ (fun A' c' => OutOK A' ws ∧ c' = c) := by sorry

end RecoveryStorage3SUM.PR
