-- Prove2me | Theorems.hex_ad.hex_36.Thm_GroundTheory_Arith_Abelian_valuationInfty_mulPullback
-- name    : GroundTheory.Arith.Abelian.valuationInfty_mulPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:45.272136+00:00
-- url     : https://prove2.me/theorems/ad36c9db-0d9f-57fb-ba70-9829545d60e5
-- title:
--   Abelian: valuation Infty mul Pullback
-- statement:
--   The Abelian construction uses the valuation Infty mul Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L52-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L52-L78

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
omit [IsAlgClosed F] [DecidableEq F]

theorem GroundTheory.Arith.Abelian.valuationInfty_mulPullback {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    (f : W.toAffine.FunctionField) :
    valuationInfty W (mulPullback W n hn0 f) = valuationInfty W f := by sorry
