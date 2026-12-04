-- Prove2me | Theorems.hex_5f.hex_6e.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_incP__apply_4929fbfce7e7
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_incP__apply_4929fbfce7e7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:29:09.73524+00:00
-- url     : https://prove2.me/theorems/5f6e18b3-cd0c-57a2-a652-0f8258b9693a
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces inc P  apply 4929fbfce7e7: P2 M Ground Theory Heights  Theta Four Pieces inc P  apply 4929fbfce7e7
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces inc P  apply 4929fbfce7e7 construction uses the P2 M Ground Theory Heights  Theta Four Pieces inc P  apply 4929fbfce7e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L32-L33

import Mathlib
import Definitions.hex_70.hex_06.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_StdFormOneNondegenerate
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global NumberField MeasureTheory TensorProduct
open scoped NumberField.AdeleRing ComplexOrder
noncomputable section
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
variable {P₁ P₂ Q₁ Q₂ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂]
open GroundTheory.Heights₂.Theta.FourPieces
variable {ω : LinearMap.BilinForm R W}

theorem P2M_GroundTheory_Heights__Theta_FourPieces_incP__apply_4929fbfce7e7 (F : FourPieces ω P₁ P₂ Q₁ Q₂) (p : P₂) :
    F.incP₂ p = F.e.symm ((0, p), (0, 0)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«incP₂_apply» := P2M_GroundTheory_Heights__Theta_FourPieces_incP__apply_4929fbfce7e7
