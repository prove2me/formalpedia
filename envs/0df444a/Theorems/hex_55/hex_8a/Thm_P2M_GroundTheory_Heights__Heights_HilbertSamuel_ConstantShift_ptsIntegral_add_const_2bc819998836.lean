-- Prove2me | Theorems.hex_55.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_ptsIntegral_add_const_2bc819998836
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_ptsIntegral_add_const_2bc819998836
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:04.434286+00:00
-- url     : https://prove2.me/theorems/558ad7a2-8c15-5d4f-b850-5d659a856929
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift pts Integral add const 2bc819998836: P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift pts Integral add const 2bc81999
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift pts Integral add const 2bc819998836 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift pts Integral add const 2bc819998836 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConstantShift.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConstantShift.lean#L45-L51

import Mathlib
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ConstantShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_ptsIntegral_add_const_2bc819998836 (P : Ideal (MRing ι)) {e : ℕ} {φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ}
    (h : ∀ j, ∃ c : ℝ, ∀ z ∈ mcPts P, φ' j z = φ j z + c) (g : ((Σ k, ι k) → ℂ) → ℝ) :
    ptsIntegral P φ' g = ptsIntegral P φ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ConstantShift».«ptsIntegral_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_ptsIntegral_add_const_2bc819998836
