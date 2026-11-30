-- Prove2me | Theorems.hex_6b.hex_18.Thm_GlobalTheory_Chamber_DampedCone_sum_vec_gen_pos
-- name    : GlobalTheory.Chamber.DampedCone.sum_vec_gen_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:01:58.239579+00:00
-- url     : https://prove2.me/theorems/6b187aea-6f21-44c0-ad48-687a22d3e23f
-- title:
--   Damped Cone: sum vec gen pos
-- statement:
--   The Damped Cone construction uses the sum vec gen pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L276-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L276-L279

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
variable {P S R : Finset (SV k)}

theorem GlobalTheory.Chamber.DampedCone.sum_vec_gen_pos (h : IsPar P) (hSP : S ⊆ P) : ∀ i, 0 < ⟪∑ v ∈ P, vec v, gen P S R i⟫_ℝ := by sorry
