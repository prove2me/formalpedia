-- Prove2me | Theorems.hex_bf.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_mul_of_isHomogeneous_556c91672d1c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_mul_of_isHomogeneous_556c91672d1c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:55.25713+00:00
-- url     : https://prove2.me/theorems/bfc36b54-e369-57f8-a5af-a74fd1cb4181
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval mul of is Homogeneous 556c91672d1c: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval mul of is Ho
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval mul of is Homogeneous 556c91672d1c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval mul of is Homogeneous 556c91672d1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L84-L92

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_mul_of_isHomogeneous_556c91672d1c {σ : Type} {G : MvPolynomial σ ℚ} {d : ℕ} (hG : G.IsHomogeneous d)
    (v : σ → ℂ) (c : ℂ) : aeval (fun j => c * v j) G = c ^ d * aeval v G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«aeval_mul_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_mul_of_isHomogeneous_556c91672d1c
