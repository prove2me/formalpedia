-- Prove2me | Theorems.hex_cd.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:45:38.378542+00:00
-- url     : https://prove2.me/theorems/cd1b9b0a-6ecf-4a87-ac56-f7e918c82f4e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num Hom apply 6a9bea33cb14: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num Hom apply 6a9bea33cb14
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num Hom apply 6a9bea33cb14 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num Hom apply 6a9bea33cb14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L55-L56

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (n : ℕ)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14 {r : ℕ} (deg : Fin r → K → ℤ) (Q : MvPolynomial (Fin r) ℤ) :
    polyNumHom I V n deg Q = polyNum I V n deg Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«polyNumHom_apply» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14
