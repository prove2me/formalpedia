-- Prove2me | Theorems.hex_5b.hex_c6.Thm_GroundTheory_Arith_Abelian_exists_eq_pow_valuation_of_le_one
-- name    : GroundTheory.Arith.Abelian.exists_eq_pow_valuation_of_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:53:28.415201+00:00
-- url     : https://prove2.me/theorems/5bc67f1b-8914-4183-82b4-0c3dd4c0639b
-- title:
--   Abelian: exists eq pow valuation of le one
-- statement:
--   The Abelian construction uses the exists eq pow valuation of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsValuation.lean#L302-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsValuation.lean#L302-L380

import Mathlib
import Definitions.hex_b5.hex_82.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsOrd
import Definitions.hex_4d.hex_31.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FunctionFieldPoint
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)
variable {W} [IsAlgClosed F] [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.exists_eq_pow_valuation_of_le_one (w : Valuation W.toAffine.FunctionField ℤᵐ⁰)
    (hF : ∀ c : F, c ≠ 0 → w (algebraMap F W.toAffine.FunctionField c) = 1)
    (hx : w (genX W) ≤ 1) (hnt : ∃ f, f ≠ 0 ∧ w f ≠ 1) :
    ∃ v : HeightOneSpectrum W.toAffine.CoordinateRing,
      (∀ a, a ∈ v.asIdeal ↔ w (algebraMap _ W.toAffine.FunctionField a) < 1) ∧
      ∃ e : ℕ, 0 < e ∧ ∀ f, w f = v.valuation W.toAffine.FunctionField f ^ e := by sorry
