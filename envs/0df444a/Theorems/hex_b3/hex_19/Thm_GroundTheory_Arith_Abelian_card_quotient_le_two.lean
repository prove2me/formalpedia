-- Prove2me | Theorems.hex_b3.hex_19.Thm_GroundTheory_Arith_Abelian_card_quotient_le_two
-- name    : GroundTheory.Arith.Abelian.card_quotient_le_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:24:52.392759+00:00
-- url     : https://prove2.me/theorems/b319846c-900c-5a39-a0ee-4e5eab9482de
-- title:
--   Abelian: card quotient le two
-- statement:
--   The Abelian construction uses the card quotient le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L80-L89

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

theorem GroundTheory.Arith.Abelian.card_quotient_le_two (hno : ∀ P Q R, P ∉ H → Q ∉ H → R ∉ H → P + Q + R ≠ 0) :
    Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ 2 := by sorry
