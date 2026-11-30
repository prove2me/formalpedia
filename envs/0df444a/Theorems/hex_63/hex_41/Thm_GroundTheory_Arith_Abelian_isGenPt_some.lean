-- Prove2me | Theorems.hex_63.hex_41.Thm_GroundTheory_Arith_Abelian_isGenPt_some
-- name    : GroundTheory.Arith.Abelian.isGenPt_some
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:49:34.527039+00:00
-- url     : https://prove2.me/theorems/634108a2-04bd-5247-b208-537b70e1de2e
-- title:
--   Abelian: is Gen Pt some
-- statement:
--   The Abelian construction uses the is Gen Pt some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L25-L27

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable (E : WeierstrassCurve F)

theorem GroundTheory.Arith.Abelian.isGenPt_some {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (E.baseChange L).toAffine.Nonsingular x y) :
    IsGenPt E (.some x y h) ↔ Transcendental F x := by sorry
