-- Prove2me | Theorems.hex_87.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_cone_ne_zero_of_mem_cellMon_b77f3928491e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_cone_ne_zero_of_mem_cellMon_b77f3928491e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:11.500194+00:00
-- url     : https://prove2.me/theorems/87f4fb4b-7875-5a1f-8911-7a6d4e3c998c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef cone ne zero of mem cell Mon b77f3928491e: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef cone ne zero of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef cone ne zero of mem cell Mon b77f3928491e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef cone ne zero of mem cell Mon b77f3928491e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L75-L85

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_cone_ne_zero_of_mem_cellMon_b77f3928491e {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {u : MRingOver ℚ ι} (hu : u ∈ KH.cellMon ℚ (fun k => ({c k} : Finset (ι k)))) : KH.mConeMapOver ℚ y u ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«cone_ne_zero_of_mem_cellMon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_cone_ne_zero_of_mem_cellMon_b77f3928491e
