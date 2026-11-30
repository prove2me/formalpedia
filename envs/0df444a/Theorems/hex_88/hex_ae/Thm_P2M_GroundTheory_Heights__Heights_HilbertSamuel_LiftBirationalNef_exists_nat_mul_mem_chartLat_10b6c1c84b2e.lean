-- Prove2me | Theorems.hex_88.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_nat_mul_mem_chartLat_10b6c1c84b2e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_nat_mul_mem_chartLat_10b6c1c84b2e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:13.146977+00:00
-- url     : https://prove2.me/theorems/88aea4d7-0624-55f8-bed1-8560495e88b7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists nat mul mem chart Lat 10b6c1c84b2e: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists nat mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists nat mul mem chart Lat 10b6c1c84b2e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists nat mul mem chart Lat 10b6c1c84b2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L148-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L148-L175

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_nat_mul_mem_chartLat_10b6c1c84b2e {y : (Σ k, ι k) → Ω} {n : K → ℤ} {s : Ω} (hs : s ∈ KH.secOver ℚ y n) :
    ∃ m : ℕ, 0 < m ∧ (m : Ω) * s ∈ chartLat y n 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«exists_nat_mul_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_nat_mul_mem_chartLat_10b6c1c84b2e
