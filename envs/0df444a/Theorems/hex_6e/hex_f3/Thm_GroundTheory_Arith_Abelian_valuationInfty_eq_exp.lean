-- Prove2me | Theorems.hex_6e.hex_f3.Thm_GroundTheory_Arith_Abelian_valuationInfty_eq_exp
-- name    : GroundTheory.Arith.Abelian.valuationInfty_eq_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T11:33:22.985375+00:00
-- url     : https://prove2.me/theorems/6ef38949-3a99-4d02-bb29-41692b293dbc
-- title:
--   Abelian: valuation Infty eq exp
-- statement:
--   The Abelian construction uses the valuation Infty eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsOrd.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsOrd.lean#L97-L99

import Mathlib
import Definitions.hex_c2.hex_94.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsNorm
import Definitions.hex_b5.hex_82.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsOrd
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
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)

theorem GroundTheory.Arith.Abelian.valuationInfty_eq_exp {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    valuationInfty W f = exp (-ordInfty W f) := by sorry
