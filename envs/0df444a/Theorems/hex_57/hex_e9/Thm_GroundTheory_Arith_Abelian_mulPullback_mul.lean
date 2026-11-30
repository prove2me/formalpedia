-- Prove2me | Theorems.hex_57.hex_e9.Thm_GroundTheory_Arith_Abelian_mulPullback_mul
-- name    : GroundTheory.Arith.Abelian.mulPullback_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:59.894228+00:00
-- url     : https://prove2.me/theorems/57e9f911-4b0f-5a7d-9062-5983ad86de7d
-- title:
--   Abelian: mul Pullback mul
-- statement:
--   The Abelian construction uses the mul Pullback mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L56-L60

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
omit [DecidableEq F] [IsAlgClosed F]

theorem GroundTheory.Arith.Abelian.mulPullback_mul {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    mulPullback W (m * n) (mul_ne_zero hm hn) = (mulPullback W m hm).comp (mulPullback W n hn) := by sorry
