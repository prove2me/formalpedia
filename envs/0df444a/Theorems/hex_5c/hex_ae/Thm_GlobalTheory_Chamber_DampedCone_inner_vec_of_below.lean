-- Prove2me | Theorems.hex_5c.hex_ae.Thm_GlobalTheory_Chamber_DampedCone_inner_vec_of_below
-- name    : GlobalTheory.Chamber.DampedCone.inner_vec_of_below
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:31.594802+00:00
-- url     : https://prove2.me/theorems/5cae420d-f1c4-4908-af6a-e3f4e880aab9
-- title:
--   Damped Cone: inner vec of below
-- statement:
--   The Damped Cone construction uses the inner vec of below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L139-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L139-L146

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

theorem GlobalTheory.Chamber.DampedCone.inner_vec_of_below {a b : SV k} (h : Below a b) :
    ⟪vec a, vec b⟫_ℝ = ⟪vec a, vec a⟫_ℝ ∧ ⟪vec a, vec a⟫_ℝ ≤ ⟪vec b, vec b⟫_ℝ := by sorry
