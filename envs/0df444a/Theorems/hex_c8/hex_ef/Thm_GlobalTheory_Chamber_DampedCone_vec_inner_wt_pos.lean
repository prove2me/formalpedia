-- Prove2me | Theorems.hex_c8.hex_ef.Thm_GlobalTheory_Chamber_DampedCone_vec_inner_wt_pos
-- name    : GlobalTheory.Chamber.DampedCone.vec_inner_wt_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:08.320732+00:00
-- url     : https://prove2.me/theorems/c8ef6fe3-8a58-4157-ba7e-75a5cc9f698f
-- title:
--   Damped Cone: vec inner wt pos
-- statement:
--   The Damped Cone construction uses the vec inner wt pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L134-L137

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

theorem GlobalTheory.Chamber.DampedCone.vec_inner_wt_pos {P Q : Finset (SV k)} (h : IsPar P) (e : Q ⊆ P) {u : SV k} (hu : u ∈ P \ Q) :
    0 < ⟪vec u, wt Q u⟫_ℝ := by sorry
