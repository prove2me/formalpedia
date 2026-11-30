-- Prove2me | Theorems.hex_6c.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_homog_prod_57e97c22c5c9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_homog_prod_57e97c22c5c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:08.186121+00:00
-- url     : https://prove2.me/theorems/6ce6bf6e-2478-51eb-bb10-685fd5a5a27c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor homog prod 57e97c22c5c9: P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor homog prod 57e97c22c5c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor homog prod 57e97c22c5c9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor homog prod 57e97c22c5c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L90-L98

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_a4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PFiniteIntegralClosure
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Conductor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_homog_prod_57e97c22c5c9 {β : Type} (s : Finset β) (F : β → MRing ι) (δ : β → K → ℕ)
    (h : ∀ b ∈ s, IsMultiHomog (F b) (δ b)) : IsMultiHomog (∏ b ∈ s, F b) (∑ b ∈ s, δ b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Conductor».«homog_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_homog_prod_57e97c22c5c9
