-- Prove2me | Theorems.hex_5d.hex_8d.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_card_torsionBy_eq_one
-- name    : GroundTheory.Arith.Abelian.isSupersingular_iff_card_torsionBy_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:46.765159+00:00
-- url     : https://prove2.me/theorems/5d8da0a0-c0ec-5f97-95a7-b2f8646af706
-- title:
--   Abelian: is Supersingular iff card torsion By eq one
-- statement:
--   The Abelian construction uses the is Supersingular iff card torsion By eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L84-L91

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
omit [CharP F p]

theorem GroundTheory.Arith.Abelian.isSupersingular_iff_card_torsionBy_eq_one :
    IsSupersingular E p ↔ Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = 1 := by sorry
