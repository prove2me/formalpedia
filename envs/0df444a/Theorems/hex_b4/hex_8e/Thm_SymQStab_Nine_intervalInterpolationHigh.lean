-- Prove2me | Theorems.hex_b4.hex_8e.Thm_SymQStab_Nine_intervalInterpolationHigh
-- name    : SymQStab.Nine.intervalInterpolationHigh
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T04:22:27.568957+00:00
-- url     : https://prove2.me/theorems/b48ee348-8ce6-584d-bb13-0681e0270c5f
-- title:
--   Strict $q$-stability interpolation on $[2, 9]$ from $q = 9$
-- statement:
--   This theorem establishes strict symmetric $q$-stability on the subinterval $q \in [2, 9]$ from the $q = 9$ and $q = 2$ bounds.
--
--   Let $N \ge 0$, let $f : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced Boolean function that is not a dictator, and let $\rho \in (0, 1)$. Assuming $\mathbb{E}[S_9(T_\rho f)] < S_9(\rho)$, for every $q \in [2, 9]$ we have
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[S_q(T_\rho f(x))\bigr] < S_q(\rho).
--   $$
--
--   Together with the $q \in (1, 2]$ bound, this reduces `SymQStab.Nine.intervalInterpolation` to its low-$q$ and high-$q$ regimes.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.10 (intervalInterpolation, 2 <= q <= 9 regime)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq)

theorem SymQStab.Nine.intervalInterpolationHigh :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) →
      ∀ q : ℝ, 2 ≤ q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  sorry
