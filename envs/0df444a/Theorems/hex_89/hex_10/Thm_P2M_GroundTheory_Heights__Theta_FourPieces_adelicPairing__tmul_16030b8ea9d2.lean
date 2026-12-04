-- Prove2me | Theorems.hex_89.hex_10.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__tmul_16030b8ea9d2
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__tmul_16030b8ea9d2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:44.388657+00:00
-- url     : https://prove2.me/theorems/89102cca-6c88-5c1d-bcd3-0bf236911b28
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  tmul 16030b8ea9d2: P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  tmul 16030b8ea9d2
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  tmul 16030b8ea9d2 construction uses the P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  tmul 16030b8ea9d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierTheta.lean#L69-L72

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
variable (K : Type*) [Field K] [NumberField K]
variable {K}
variable {W P₁ P₂ Q₁ Q₂ : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
open GroundTheory.Heights₂.Theta.FourPieces
variable {ω : LinearMap.BilinForm K W}

theorem P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__tmul_16030b8ea9d2 (F : FourPieces ω P₁ P₂ Q₁ Q₂) (a a' : 𝔸[K]) (p : P₂) (q : Q₂) :
    F.adelicPairing₂ (a ⊗ₜ p) (a' ⊗ₜ q) = algebraMap K 𝔸[K] (F.a₂ p q) * (a * a') := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«adelicPairing₂_tmul» := P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__tmul_16030b8ea9d2
