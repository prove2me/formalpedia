-- Prove2me | Theorems.hex_7b.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_pull_12d498481318
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_pull_12d498481318
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:14:01.612277+00:00
-- url     : https://prove2.me/theorems/7bde41f8-e3b6-5cad-8da6-1004ef755b10
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section pull 12d498481318: P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section pull 12d498481318
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section pull 12d498481318 construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis hom Of Section pull 12d498481318 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L137-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L137-L152

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
variable {T Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_pull_12d498481318 (g : T ⟶ Z) (M : Z.Modules) (t : Γ(M, ⊤))
    (hW : ⊤ ≤ g ⁻¹ᵁ (⊤ : Z.Opens)) :
    homOfSection ((Scheme.Modules.pullback g).obj M) hW (pullSectionOn g M ⊤ t) =
      (pullbackStructureIso g).inv ≫ (Scheme.Modules.pullback g).map (homOfSection M le_rfl t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«homOfSection_pull» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_pull_12d498481318
