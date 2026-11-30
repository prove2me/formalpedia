-- Prove2me | Theorems.hex_9d.hex_d5.Thm_GroundTheory_Arith_Abelian_exists_algebraMap_mul_eq_of_divisorOf_eq
-- name    : GroundTheory.Arith.Abelian.exists_algebraMap_mul_eq_of_divisorOf_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:44.906806+00:00
-- url     : https://prove2.me/theorems/9dd5ae77-2978-5814-8f1c-bf4d1ea91b51
-- title:
--   Abelian: exists algebra Map mul eq of divisor Of eq
-- statement:
--   The Abelian construction uses the exists algebra Map mul eq of divisor Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L126-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L126-L138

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

theorem GroundTheory.Arith.Abelian.exists_algebraMap_mul_eq_of_divisorOf_eq {f g : W.toAffine.FunctionField} (hf : f ≠ 0)
    (hg : g ≠ 0) (h : divisorOf W f = divisorOf W g) : ∃ c : F, c ≠ 0 ∧ ι c * f = g := by sorry
