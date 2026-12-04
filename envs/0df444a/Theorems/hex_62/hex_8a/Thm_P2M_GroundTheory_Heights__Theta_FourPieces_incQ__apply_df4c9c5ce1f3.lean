-- Prove2me | Theorems.hex_62.hex_8a.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_incQ__apply_df4c9c5ce1f3
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_incQ__apply_df4c9c5ce1f3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:29:12.502179+00:00
-- url     : https://prove2.me/theorems/628aa325-cba6-5742-881e-5c48a332f840
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces inc Q  apply df4c9c5ce1f3: P2 M Ground Theory Heights  Theta Four Pieces inc Q  apply df4c9c5ce1f3
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces inc Q  apply df4c9c5ce1f3 construction uses the P2 M Ground Theory Heights  Theta Four Pieces inc Q  apply df4c9c5ce1f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L35-L36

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

theorem P2M_GroundTheory_Heights__Theta_FourPieces_incQ__apply_df4c9c5ce1f3 (F : FourPieces ω P₁ P₂ Q₁ Q₂) (q : Q₂) :
    F.incQ₂ q = F.e.symm ((0, 0), (0, q)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«incQ₂_apply» := P2M_GroundTheory_Heights__Theta_FourPieces_incQ__apply_df4c9c5ce1f3
