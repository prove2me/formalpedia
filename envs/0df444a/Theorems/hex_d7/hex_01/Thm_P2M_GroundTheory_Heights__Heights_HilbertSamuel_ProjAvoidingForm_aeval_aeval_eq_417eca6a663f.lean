-- Prove2me | Theorems.hex_d7.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_aeval_eq_417eca6a663f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_aeval_eq_417eca6a663f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:50.518396+00:00
-- url     : https://prove2.me/theorems/d701abec-aaaa-51b6-b711-0f05dd0afcc8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval aeval eq 417eca6a663f: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval aeval eq 417eca6a663f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval aeval eq 417eca6a663f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form aeval aeval eq 417eca6a663f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L201-L203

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_aeval_eq_417eca6a663f {σ τ S : Type} [CommRing S] [Algebra ℚ S] (u : τ → S) (ℓ : σ → MvPolynomial τ ℚ)
    (G : MvPolynomial σ ℚ) : aeval u (aeval ℓ G) = aeval (fun j => aeval u (ℓ j)) G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«aeval_aeval_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_aeval_eq_417eca6a663f
