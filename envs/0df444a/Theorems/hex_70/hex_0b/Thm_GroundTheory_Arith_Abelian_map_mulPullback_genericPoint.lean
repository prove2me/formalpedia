-- Prove2me | Theorems.hex_70.hex_0b.Thm_GroundTheory_Arith_Abelian_map_mulPullback_genericPoint
-- name    : GroundTheory.Arith.Abelian.map_mulPullback_genericPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:20.132401+00:00
-- url     : https://prove2.me/theorems/700b4b99-891b-4275-a1fb-889ddddafa81
-- title:
--   Abelian: map mul Pullback generic Point
-- statement:
--   The Abelian construction uses the map mul Pullback generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L23-L27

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
omit [DecidableEq F]

theorem GroundTheory.Arith.Abelian.map_mulPullback_genericPoint {n : ℤ} (hn : n ≠ 0) :
    Point.map (mulPullback W n hn) (genericPoint W) = n • genericPoint W := by sorry
