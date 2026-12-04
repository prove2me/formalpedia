-- Prove2me | Theorems.hex_a6.hex_35.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_form_incP__incQ__a7042d7c8ba2
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_form_incP__incQ__a7042d7c8ba2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:55.893663+00:00
-- url     : https://prove2.me/theorems/a6356f3b-6e3c-5287-8e04-327088f2eef6
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces form inc P  inc Q  a7042d7c8ba2: P2 M Ground Theory Heights  Theta Four Pieces form inc P  inc Q  a7042d7c8ba2
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces form inc P  inc Q  a7042d7c8ba2 construction uses the P2 M Ground Theory Heights  Theta Four Pieces form inc P  inc Q  a7042d7c8ba2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L38-L41

import Mathlib
import Definitions.hex_70.hex_06.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_StdFormOneNondegenerate
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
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

theorem P2M_GroundTheory_Heights__Theta_FourPieces_form_incP__incQ__a7042d7c8ba2 (F : FourPieces ω P₁ P₂ Q₁ Q₂) (p : P₂) (q : Q₂) :
    ω (F.incP₂ p) (F.incQ₂ q) = F.a₂ p q := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«form_incP₂_incQ₂» := P2M_GroundTheory_Heights__Theta_FourPieces_form_incP__incQ__a7042d7c8ba2
