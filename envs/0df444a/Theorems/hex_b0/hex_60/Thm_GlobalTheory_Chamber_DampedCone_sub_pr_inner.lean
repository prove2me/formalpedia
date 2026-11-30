-- Prove2me | Theorems.hex_b0.hex_60.Thm_GlobalTheory_Chamber_DampedCone_sub_pr_inner
-- name    : GlobalTheory.Chamber.DampedCone.sub_pr_inner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:01:36.488604+00:00
-- url     : https://prove2.me/theorems/b0604b2f-4c7a-4e88-be14-c3d7318cbdb4
-- title:
--   Damped Cone: sub pr inner
-- statement:
--   The Damped Cone construction uses the sub pr inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L112-L113

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}

theorem GlobalTheory.Chamber.DampedCone.sub_pr_inner {P : Finset (SV k)} (x : A0 k) {y : A0 k} (hy : y ∈ aP P) : ⟪x - pr P x, y⟫_ℝ = 0 := by sorry
