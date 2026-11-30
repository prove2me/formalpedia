-- Prove2me | Theorems.hex_91.hex_fa.Thm_GroundTheory_Arith_Abelian_card_torsionBy_prime_lt
-- name    : GroundTheory.Arith.Abelian.card_torsionBy_prime_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:19.430325+00:00
-- url     : https://prove2.me/theorems/91fa2b0b-39f2-5efd-b372-811fb887099d
-- title:
--   Abelian: card torsion By prime lt
-- statement:
--   The Abelian construction uses the card torsion By prime lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L46-L49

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
omit [IsAlgClosed F]

theorem GroundTheory.Arith.Abelian.card_torsionBy_prime_lt :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) < p ^ 2 := by sorry
