-- Prove2me | Theorems.hex_bc.hex_d0.Thm_GroundTheory_Arith_Abelian_card_ker_mulIsogeny_natCast
-- name    : GroundTheory.Arith.Abelian.card_ker_mulIsogeny_natCast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:39.71516+00:00
-- url     : https://prove2.me/theorems/bcd0c4d4-6093-5520-bddc-268c2cc3962e
-- title:
--   Abelian: card ker mul Isogeny nat Cast
-- statement:
--   The Abelian construction uses the card ker mul Isogeny nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L207-L212

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit hp [CharP F p]

theorem GroundTheory.Arith.Abelian.card_ker_mulIsogeny_natCast (hn : (p : ℤ) ≠ 0) :
    Nat.card (mulIsogeny E p hn).pointHom.ker =
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) := by sorry
