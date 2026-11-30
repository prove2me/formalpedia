-- Prove2me | Theorems.hex_ac.hex_49.Thm_FourBlockIP_Cor8_lp_unbounded_ip_unbounded
-- name    : FourBlockIP.Cor8.lp_unbounded_ip_unbounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:34:55.602947+00:00
-- url     : https://prove2.me/theorems/ac496b37-c2ea-4e93-80d0-5955bed12002
-- title:
--   If the LP relaxation is unbounded, a feasible integer program is unbounded (Koutecký–Lassota–Ligthart, proof of Corollary 8)
-- statement:
--   Let $A\in\mathbb Z^{m\times N}$, $b\in\mathbb Z^m$, let $l\in(\mathbb Z\cup\{-\infty\})^N$ and $u\in(\mathbb Z\cup\{+\infty\})^N$ be lower and upper bounds (an infinite bound means that the corresponding constraint is absent), and let $c\in\mathbb R^N$. Suppose that the linear programming relaxation
--
--   $$\min\{c^\top y\mid Ay=b,\ l\le y\le u,\ y\in\mathbb R^N\}$$
--
--   is unbounded, i.e. its objective takes arbitrarily negative values on feasible points, and that the integer program
--
--   $$\min\{c^\top x\mid Ax=b,\ l\le x\le u,\ x\in\mathbb Z^N\}\tag{9}$$
--
--   has a feasible point. Then (9) is unbounded as well: for every $M\in\mathbb R$ there is a feasible $x\in\mathbb Z^N$ with $c^\top x<M$.
--
--   Since an infeasible integer program is trivially not unbounded, this gives the source's statement that, when the LP relaxation is unbounded, the IP is unbounded if and only if it is feasible. Feasibility can then be decided by solving (9) with the zero objective, whose LP relaxation is bounded.
--
--   **Formalization Note** Infinite bounds are encoded by `none` in `Option ℤ`; a bound `some a` imposes the corresponding inequality. Unboundedness is stated as "for every real $M$ there is a feasible point with objective value below $M$".
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 15, proof of Corollary 8: 'If the LP relaxation is unbounded, the IP is unbounded if and only if it is feasible, which can be determined by solving (9) for c = 0, which will have a bounded LP relaxation.'

import Mathlib

namespace FourBlockIP.Cor8

theorem lp_unbounded_ip_unbounded {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (b : Fin m → ℤ)
    (l u : Fin N → Option ℤ) (c : Fin N → ℝ)
    (hunb : ∀ M : ℝ, ∃ y : Fin N → ℝ, (∀ i, ∑ j, (A i j : ℝ) * y j = b i) ∧
      (∀ j a, l j = some a → (a : ℝ) ≤ y j) ∧ (∀ j a, u j = some a → y j ≤ a) ∧
      ∑ j, c j * y j < M)
    (hfeas : ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧
      (∀ j a, l j = some a → a ≤ x j) ∧ (∀ j a, u j = some a → x j ≤ a)) :
    ∀ M : ℝ, ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧
      (∀ j a, l j = some a → a ≤ x j) ∧ (∀ j a, u j = some a → x j ≤ a) ∧
      ∑ j, c j * (x j : ℝ) < M := by sorry

end FourBlockIP.Cor8
