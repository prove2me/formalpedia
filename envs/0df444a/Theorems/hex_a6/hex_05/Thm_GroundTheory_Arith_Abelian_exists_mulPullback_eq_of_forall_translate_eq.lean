-- Prove2me | Theorems.hex_a6.hex_05.Thm_GroundTheory_Arith_Abelian_exists_mulPullback_eq_of_forall_translate_eq
-- name    : GroundTheory.Arith.Abelian.exists_mulPullback_eq_of_forall_translate_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:54.426241+00:00
-- url     : https://prove2.me/theorems/a6052b8b-96c6-5b83-a78e-df57a8062869
-- title:
--   Abelian: exists mul Pullback eq of forall translate eq
-- statement:
--   The Abelian construction uses the exists mul Pullback eq of forall translate eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean#L63-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean#L63-L90

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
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
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.exists_mulPullback_eq_of_forall_translate_eq {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    {g : W.toAffine.FunctionField} (h : ∀ S : W.toAffine.Point, n • S = 0 → translate W S g = g) :
    ∃ f, mulPullback W n hn0 f = g := by sorry
