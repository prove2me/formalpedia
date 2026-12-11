-- Prove2me | Theorems.hex_90.hex_80.Thm_SymQStab_Nine_intervalInterpolationLow
-- name    : SymQStab.Nine.intervalInterpolationLow
-- status  : Open
-- author  : @もち
-- created : 2026-12-11T04:22:27.137106+00:00
-- url     : https://prove2.me/theorems/9080f2ea-6068-54a7-991e-562fa8e9c8f9
-- title:
--   Strict $q$-stability interpolation on $(1, 2]$ from $q = 9$
-- statement:
--   This theorem establishes strict symmetric $q$-stability on the subinterval $q \in (1, 2]$ under the hypotheses of `SymQStab.Nine.intervalInterpolation`.
--
--   Let $N \ge 0$, let $f : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced Boolean function that is not a dictator, and let $\rho \in (0, 1)$. Assuming $\mathbb{E}[S_9(T_\rho f)] < S_9(\rho)$, for every $q \in (1, 2]$ we have
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[S_q(T_\rho f(x))\bigr] < S_q(\rho).
--   $$
--
--   Together with the $q \in [2, 9]$ interpolation bound, this reduces `SymQStab.Nine.intervalInterpolation` to its low-$q$ and high-$q$ regimes.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.10 (intervalInterpolation, 1 < q <= 2 regime)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq)

theorem SymQStab.Nine.intervalInterpolationLow :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) →
      ∀ q : ℝ, 1 < q → q ≤ 2 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  sorry
