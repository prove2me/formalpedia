-- Prove2me | Theorems.hex_70.hex_f6.Thm_RecoveryStorage3SUM_PR_ph_head
-- name    : RecoveryStorage3SUM.PR.ph_head
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:29.584101+00:00
-- url     : https://prove2.me/theorems/70f6cb81-9c4e-54ce-87d3-bd7a83d87e57
-- title:
--   Preprocessing phase: header
-- statement:
--   This phase is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Store the header, the sorted set $B$ and the sample $R$, and set the write pointer.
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

/-- P8: header, sorted `B`, `R`; write pointer; guest area still zero. -/
theorem ph_head (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w) c, X.S_att A → X.ExtInit A →
    Runs X.E ph A c (κ * X.sh0) (fun A' c' => X.S_att A' ∧ EL A' 1 X.headW ∧
      VI A' vWP (1 + X.headW.length : ℕ) ∧ EZ A' (2 ^ (X.w - 2)) ∧ c' = c) := by sorry

end RecoveryStorage3SUM.PR
