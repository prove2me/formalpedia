-- Prove2me | Theorems.hex_61.hex_16.Thm_GroundTheory_Arith_Abelian_card_torsionBy_pow_succ
-- name    : GroundTheory.Arith.Abelian.card_torsionBy_pow_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:21.698695+00:00
-- url     : https://prove2.me/theorems/6116fe49-3e5b-5651-b983-65b2d6c8fc9a
-- title:
--   Abelian: card torsion By pow succ
-- statement:
--   The Abelian construction uses the card torsion By pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L148-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L148-L155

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

theorem GroundTheory.Arith.Abelian.card_torsionBy_pow_succ (r : ℕ) :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point ((p ^ (r + 1) : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) *
        Nat.card (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ)) := by sorry
