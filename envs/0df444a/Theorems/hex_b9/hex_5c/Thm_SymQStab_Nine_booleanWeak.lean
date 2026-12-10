-- Prove2me | Theorems.hex_b9.hex_5c.Thm_SymQStab_Nine_booleanWeak
-- name    : SymQStab.Nine.booleanWeak
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:24:53.396955+00:00
-- url     : https://prove2.me/theorems/b95c9569-4b13-5337-82a3-215a1c924251
-- title:
--   Weak q = 9 inequality for balanced Boolean functions
-- statement:
--   ## The weak $q = 9$ inequality for Boolean functions (Theorem 1.3, Boolean case)
--
--   For every $n \ge 0$, every balanced Boolean $f : \{-1,1\}^n \to \{-1,1\}$ and every $\rho \in [-1,1]$,
--
--   $\mathbb{E}\!\left[F_9(T_\rho f)\right] \le F_9(|\rho|).$
--
--   This is the Boolean instance of Theorem 1.3. It combines the strict inequality on the interior correlations with the two boundary correlations $\rho = 0$ and $|\rho| = 1$, where equality holds for every balanced function.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.booleanWeak :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ| := by
  sorry
