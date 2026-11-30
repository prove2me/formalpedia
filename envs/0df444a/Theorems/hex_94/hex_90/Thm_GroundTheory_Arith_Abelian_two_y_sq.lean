-- Prove2me | Theorems.hex_94.hex_90.Thm_GroundTheory_Arith_Abelian_two_y_sq
-- name    : GroundTheory.Arith.Abelian.two_y_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:17:30.291117+00:00
-- url     : https://prove2.me/theorems/94904d18-7d47-48a8-a3b3-4826a465e0e7
-- title:
--   Abelian: two y sq
-- statement:
--   The Abelian construction uses the two y sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisionPoints.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisionPoints.lean#L161-L165

import Mathlib
import Definitions.hex_4b.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_NormEDS
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.two_y_sq {x y : R} (h : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by sorry
