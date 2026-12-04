-- Prove2me | Theorems.hex_c8.hex_14.Thm_UpperTheory_iteratedFiberPower_zero_isIso_and_succ_isPullback
-- name    : UpperTheory.iteratedFiberPower_zero_isIso_and_succ_isPullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:38:07.119863+00:00
-- url     : https://prove2.me/theorems/c81423e8-9f92-5d8f-b985-35ab86b815ca
-- title:
--   Upper Theory: iterated Fiber Power zero is Iso and succ is Pullback
-- statement:
--   The Upper Theory construction uses the iterated Fiber Power zero is Iso and succ is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IteratedFiberPowerZeroIsIsoAndSuccIsPullback.lean#L39-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IteratedFiberPowerZeroIsIsoAndSuccIsPullback.lean#L39-L70

import Mathlib
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_a7.hex_f0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_WeilOneD
import Definitions.hex_c1.hex_74.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IteratedFiberPowerZeroIsIsoAndSuccIsPullback
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC UpperTheory.Et
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem UpperTheory.iteratedFiberPower_zero_isIso_and_succ_isPullback :
    ∀ {S : Scheme.{0}} (A : Over S), IsIso (GlobalTheory.KS.pow A 0).hom ∧ ∀ m : ℕ, ∃ (u : (GlobalTheory.KS.pow A (m + 1)).left ⟶ (GlobalTheory.KS.pow A m).left) (v : (GlobalTheory.KS.pow A (m + 1)).left ⟶ A.left), IsPullback u v (GlobalTheory.KS.pow A m).hom A.hom ∧ u ≫ (GlobalTheory.KS.pow A m).hom = (GlobalTheory.KS.pow A (m + 1)).hom := by sorry
