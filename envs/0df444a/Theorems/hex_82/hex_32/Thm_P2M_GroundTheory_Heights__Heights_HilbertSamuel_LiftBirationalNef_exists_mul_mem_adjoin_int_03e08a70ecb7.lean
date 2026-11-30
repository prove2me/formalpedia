-- Prove2me | Theorems.hex_82.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_mul_mem_adjoin_int_03e08a70ecb7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_mul_mem_adjoin_int_03e08a70ecb7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:13.402162+00:00
-- url     : https://prove2.me/theorems/8232bd1c-b22e-51db-836e-31e06a51771e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists mul mem adjoin int 03e08a70ecb7: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists mul mem adj
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists mul mem adjoin int 03e08a70ecb7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists mul mem adjoin int 03e08a70ecb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L122-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L122-L146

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_mul_mem_adjoin_int_03e08a70ecb7 {T : Set Ω} {x : Ω} (hx : x ∈ Algebra.adjoin ℚ T) :
    ∃ m : ℕ, 0 < m ∧ (m : Ω) * x ∈ Algebra.adjoin ℤ T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«exists_mul_mem_adjoin_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_mul_mem_adjoin_int_03e08a70ecb7
