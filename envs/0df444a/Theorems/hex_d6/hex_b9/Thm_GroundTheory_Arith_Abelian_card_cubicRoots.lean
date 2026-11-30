-- Prove2me | Theorems.hex_d6.hex_b9.Thm_GroundTheory_Arith_Abelian_card_cubicRoots
-- name    : GroundTheory.Arith.Abelian.card_cubicRoots
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:29.035147+00:00
-- url     : https://prove2.me/theorems/d6b9a53d-d6ae-5f01-9ab2-857b6ba5be91
-- title:
--   Abelian: card cubic Roots
-- statement:
--   The Abelian construction uses the card cubic Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L34-L39

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k]

theorem GroundTheory.Arith.Abelian.card_cubicRoots {a b c d : k} (ha : a ≠ 0) : (cubicRoots a b c d).card ≤ 3 := by sorry
