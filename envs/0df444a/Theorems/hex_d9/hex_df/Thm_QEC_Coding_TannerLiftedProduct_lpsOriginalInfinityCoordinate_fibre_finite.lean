-- Prove2me | Theorems.hex_d9.hex_df.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalInfinityCoordinate_fibre_finite
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityCoordinate_fibre_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:03:27.515568+00:00
-- url     : https://prove2.me/theorems/d9dfd912-fd75-4b66-b292-b2df44fd7a62
-- title:
--   Tanner Lifted Product: lps Original Infinity Coordinate fibre finite
-- statement:
--   Every actual infinity-coordinate fibre is finite using genuine interior j fibres and finite cusps.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalInfinityFiniteFibres.lean#L34-L50
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalInfinityFiniteFibres.lean#L34-L50

import Definitions.hex_cc.hex_9a.Def_QEC_Coding_ExpanderCodes_LPSOriginalInfinityRegularPoints
import Definitions.hex_87.hex_30.Def_QEC_Coding_ExpanderCodes_LPSOriginalFiniteInteriorFibres
import Definitions.hex_e8.hex_b3.Def_QEC_Coding_ExpanderCodes_LPSOriginalInfinityFiniteFibres
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular BigOperators
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalInfinityFiniteFibresDictionary001
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalInfinityFiniteFibresDictionary002
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalInfinityFiniteFibresDictionary003
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalInfinityFiniteFibresDictionary004
local notation "Q" => MulAction.orbitRel.Quotient
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ
local notation "C" => CuspOrbits
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))
local notation "S" => lpsOriginalInfinityRegularPoints N hpos hN

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityCoordinate_fibre_finite (α : ℂ) :
    {x : S | lpsOriginalInfinityCoordinate N hpos hN x = α}.Finite := by sorry
