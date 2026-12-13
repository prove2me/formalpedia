-- Prove2me | Theorems.hex_53.hex_6a.Thm_SymQStab_Half_regime4
-- name    : SymQStab.Half.regime4
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:53.360908+00:00
-- url     : https://prove2.me/theorems/536acc4c-07b7-531f-88e1-1ac6327a3609
-- title:
--   Regime IV: the half-order inequality on 9/10 <= |rho| < 1
-- statement:
--   ## Regime IV: the high-correlation boundary layer $9/10 \le |\rho| < 1$ (Section 4.5)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $9/10 \le |\rho| < 1$,
--
--   $0 \le \Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|).$
--
--   Two obstructions appear at once as the crossover probability tends to zero: no family of bounded-degree polynomial profiles can match both the linear boundary slope and the sharp Gaussian isoperimetric curvature at balance, and any asymmetric kernel has asymmetric limits on sparse and dense monotone functions. The proof pairs a function with its monotone dual and inducts on the geometric mean of the two one-sided normalized expectations against a universal closed-form profile that coincides with the normalized Gaussian isoperimetric profile on $[1/4, 3/4]$.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.regime4 :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 → 0 ≤ deficit ρ f := by
  sorry
