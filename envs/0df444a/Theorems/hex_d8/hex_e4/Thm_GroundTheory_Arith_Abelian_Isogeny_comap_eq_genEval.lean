-- Prove2me | Theorems.hex_d8.hex_e4.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_eq_genEval
-- name    : GroundTheory.Arith.Abelian.Isogeny.comap_eq_genEval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:42:11.258842+00:00
-- url     : https://prove2.me/theorems/d8e440a2-aef0-45d1-bb83-321729878c03
-- title:
--   Isogeny: comap eq gen Eval
-- statement:
--   The Isogeny construction uses the comap eq gen Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L180-L181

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

theorem GroundTheory.Arith.Abelian.Isogeny.comap_eq_genEval (φ : Isogeny E E') : φ.comap = genEval E' φ.1 φ.isGenPt := by sorry
