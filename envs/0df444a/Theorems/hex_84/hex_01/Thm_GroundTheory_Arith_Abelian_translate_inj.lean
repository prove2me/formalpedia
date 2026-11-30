-- Prove2me | Theorems.hex_84.hex_01.Thm_GroundTheory_Arith_Abelian_translate_inj
-- name    : GroundTheory.Arith.Abelian.translate_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:16:02.173408+00:00
-- url     : https://prove2.me/theorems/84019f97-852b-5520-9e0c-ca782cb6bbc2
-- title:
--   Abelian: translate inj
-- statement:
--   The Abelian construction uses the translate inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean#L13-L16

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

theorem GroundTheory.Arith.Abelian.translate_inj {S S' : W.toAffine.Point} (h : translate W S = translate W S') : S = S' := by sorry
