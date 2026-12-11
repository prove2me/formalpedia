-- Prove2me | Theorems.hex_68.hex_8a.Thm_SymQStab_Nine_intervalInterpolation
-- name    : SymQStab.Nine.intervalInterpolation
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:24:55.141091+00:00
-- url     : https://prove2.me/theorems/688aa02e-09ec-5e59-9690-b04072c9da7f
-- title:
--   The endpoint-to-interval interpolation property for symmetric q-stability
-- statement:
--   ## The $[a,b]$ interval interpolation property (Section 3.3)
--
--   If the strict symmetric $q$-stability inequality holds at the sharp upper endpoint $q = 9$ for a balanced Boolean non-dictator $f$ at correlation $0 < \rho < 1$, then it holds at **every** $q$ with $1 < q \le 9$.
--
--   This is the upper half of the manuscript's $[a, b]$ interpolation property (Section 3.3) with $(a, b) = (1/2, 9)$. The manuscript's property needs the $q = 1/2$ endpoint as well as the $q = 9$ endpoint; the $[1/2, 1)$ half is the separate proposition $QHalfToOneBounded$ (Corollary 3.6 part (1)), which this card does not derive; this card states the $q = 9$-alone form, proved upstream as `delta_neg_Ioc_one_nine_of_nine_neg` (YuQ9/Reduction/Descartes.lean). The $(1, 2]$ step is the separate card `SymQStab.Nine.intervalInterpolationLow`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.intervalInterpolation :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) →
      ∀ q : ℝ, 1 < q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  sorry
