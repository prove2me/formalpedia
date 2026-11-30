-- Prove2me | Theorems.hex_5b.hex_79.Thm_GroundTheory_Arith_Abelian_eq_of_valuationPoint_pow_eq_pow
-- name    : GroundTheory.Arith.Abelian.eq_of_valuationPoint_pow_eq_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:34.538551+00:00
-- url     : https://prove2.me/theorems/5b791bc9-a460-534e-a40b-93d27c0998ed
-- title:
--   Abelian: eq of valuation Point pow eq pow
-- statement:
--   The Abelian construction uses the eq of valuation Point pow eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyValuation.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyValuation.lean#L161-L167

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F]
variable {W : WeierstrassCurve F} [IsAlgClosed F] [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.eq_of_valuationPoint_pow_eq_pow (P : W.toAffine.Point) {e e' : ℕ}
    (h : ∀ f, valuationPoint W P f ^ e = valuationPoint W P f ^ e') : e = e' := by sorry
