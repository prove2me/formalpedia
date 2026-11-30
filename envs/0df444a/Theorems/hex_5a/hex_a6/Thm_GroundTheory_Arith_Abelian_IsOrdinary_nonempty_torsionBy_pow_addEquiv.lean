-- Prove2me | Theorems.hex_5a.hex_a6.Thm_GroundTheory_Arith_Abelian_IsOrdinary_nonempty_torsionBy_pow_addEquiv
-- name    : GroundTheory.Arith.Abelian.IsOrdinary.nonempty_torsionBy_pow_addEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:42.996145+00:00
-- url     : https://prove2.me/theorems/5aa693e8-338f-50c9-9f05-68fce6883208
-- title:
--   Is Ordinary: nonempty torsion By pow add Equiv
-- statement:
--   The Is Ordinary construction uses the nonempty torsion By pow add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L185-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L185-L196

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

theorem GroundTheory.Arith.Abelian.IsOrdinary.nonempty_torsionBy_pow_addEquiv (h : IsOrdinary E p) (r : ℕ) :
    Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) ≃+ ZMod (p ^ r)) := by sorry
