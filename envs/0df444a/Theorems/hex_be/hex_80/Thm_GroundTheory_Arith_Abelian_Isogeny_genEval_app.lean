-- Prove2me | Theorems.hex_be.hex_80.Thm_GroundTheory_Arith_Abelian_Isogeny_genEval_app
-- name    : GroundTheory.Arith.Abelian.Isogeny.genEval_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:41:43.600807+00:00
-- url     : https://prove2.me/theorems/be802c1d-9d56-550f-9b04-7f7d92a8a27f
-- title:
--   Isogeny: gen Eval app
-- statement:
--   The Isogeny construction uses the gen Eval app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L197-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L197-L200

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
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.genEval_app (φ : Isogeny E E') {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    (P : (E.baseChange L).toAffine.Point) (hP : IsGenPt E P) :
    genEval E' (φ.app P hP) (φ.isGenPt_app P hP) = (genEval E P hP).comp φ.comap := by sorry
