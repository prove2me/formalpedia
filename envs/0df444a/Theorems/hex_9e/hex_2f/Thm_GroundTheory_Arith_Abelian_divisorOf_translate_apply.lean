-- Prove2me | Theorems.hex_9e.hex_2f.Thm_GroundTheory_Arith_Abelian_divisorOf_translate_apply
-- name    : GroundTheory.Arith.Abelian.divisorOf_translate_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:45.576639+00:00
-- url     : https://prove2.me/theorems/9e2fb35b-9c8d-5858-8bf7-a3a212565aeb
-- title:
--   Abelian: divisor Of translate apply
-- statement:
--   The Abelian construction uses the divisor Of translate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L50-L52

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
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
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField

theorem GroundTheory.Arith.Abelian.divisorOf_translate_apply (R : W.toAffine.Point) {f : W.toAffine.FunctionField} (hf : f ≠ 0)
    (P : W.toAffine.Point) : divisorOf W (translate W R f) P = divisorOf W f (P + R) := by sorry
