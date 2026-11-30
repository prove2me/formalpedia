-- Prove2me | Theorems.hex_a3.hex_ce.Thm_GroundTheory_Arith_Abelian_mulPullback_genX
-- name    : GroundTheory.Arith.Abelian.mulPullback_genX
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:20.009631+00:00
-- url     : https://prove2.me/theorems/a3ce6cff-ef13-4a95-b547-b42063ef104a
-- title:
--   Abelian: mul Pullback gen X
-- statement:
--   The Abelian construction uses the mul Pullback gen X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L18-L20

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

theorem GroundTheory.Arith.Abelian.mulPullback_genX {n : ℤ} (hn : n ≠ 0) :
    mulPullback W n hn (genX W) = aeval (genX W) (W.Φ n) / aeval (genX W) (W.ΨSq n) := by sorry
