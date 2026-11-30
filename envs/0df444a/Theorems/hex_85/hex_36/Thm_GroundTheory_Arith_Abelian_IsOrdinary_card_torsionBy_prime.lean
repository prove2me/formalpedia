-- Prove2me | Theorems.hex_85.hex_36.Thm_GroundTheory_Arith_Abelian_IsOrdinary_card_torsionBy_prime
-- name    : GroundTheory.Arith.Abelian.IsOrdinary.card_torsionBy_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:18.809877+00:00
-- url     : https://prove2.me/theorems/853682e8-43d4-53c3-af75-58b1b2c5ef7c
-- title:
--   Is Ordinary: card torsion By prime
-- statement:
--   The Is Ordinary construction uses the card torsion By prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L93-L96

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

theorem GroundTheory.Arith.Abelian.IsOrdinary.card_torsionBy_prime (h : IsOrdinary E p) :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = p := by sorry
