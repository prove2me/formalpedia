-- Prove2me | Theorems.hex_5f.hex_a7.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalField_integral_iff_noInteriorPole
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalField_integral_iff_noInteriorPole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:07:22.909902+00:00
-- url     : https://prove2.me/theorems/5fa70d6f-9c04-43e3-be0a-d74084eba777
-- title:
--   Tanner Lifted Product: lps Original Field integral iff no Interior Pole
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Field integral iff no Interior Pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalFieldIntegral.lean#L75-L103
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalFieldIntegral.lean#L75-L103

import Definitions.hex_4d.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizedIntegral
import Definitions.hex_3f.hex_5c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalMeromorphicOrder
import Definitions.hex_e6.hex_56.Def_QEC_Coding_ExpanderCodes_LPSOriginalFieldIntegral
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalFieldIntegralDictionary001
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
local notation "E" => lpsOriginalFilledMeromorphicRestrictionSubfield N hN
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalFieldIntegralDictionary002
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalFieldIntegralDictionary003

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalField_integral_iff_noInteriorPole (f : K) :
    IsIntegral P f ↔ ∀ x : MulAction.orbitRel.Quotient
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
      0 ≤ lpsOriginalFieldLocalOrder N hN hpos (Sum.inl x) f := by sorry
