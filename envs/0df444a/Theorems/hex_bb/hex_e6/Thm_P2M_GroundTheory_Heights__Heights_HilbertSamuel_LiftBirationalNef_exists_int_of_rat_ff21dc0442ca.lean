-- Prove2me | Theorems.hex_bb.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_int_of_rat_ff21dc0442ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_int_of_rat_ff21dc0442ca
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:19.354945+00:00
-- url     : https://prove2.me/theorems/bbe6e9e2-c678-5408-95ff-bc24e9f916ff
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists int of rat ff21dc0442ca: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists int of rat ff21dc04
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists int of rat ff21dc0442ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef exists int of rat ff21dc0442ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L18-L32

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_int_of_rat_ff21dc0442ca (f : MRingOver ℚ ι) :
    ∃ (m : ℕ) (F : MRing ι), 0 < m ∧ MvPolynomial.map (Int.castRingHom ℚ) F = C (m : ℚ) * f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«exists_int_of_rat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_int_of_rat_ff21dc0442ca
