-- Prove2me | Theorems.hex_d1.hex_55.Thm_GroundTheory_Arith_Abelian_torsionBy_pow_eq_bot_or_nonempty_addEquiv
-- name    : GroundTheory.Arith.Abelian.torsionBy_pow_eq_bot_or_nonempty_addEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:35:13.929425+00:00
-- url     : https://prove2.me/theorems/d1554bab-9448-4b73-a9d2-35b45d47b099
-- title:
--   Abelian: torsion By pow eq bot or nonempty add Equiv
-- statement:
--   The Abelian construction uses the torsion By pow eq bot or nonempty add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L198-L203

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

theorem GroundTheory.Arith.Abelian.torsionBy_pow_eq_bot_or_nonempty_addEquiv (r : ℕ) :
    AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) = ⊥ ∨
      Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) ≃+ ZMod (p ^ r)) := by sorry
