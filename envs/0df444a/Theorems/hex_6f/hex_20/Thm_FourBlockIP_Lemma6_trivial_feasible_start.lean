-- Prove2me | Theorems.hex_6f.hex_20.Thm_FourBlockIP_Lemma6_trivial_feasible_start
-- name    : FourBlockIP.Lemma6.trivial_feasible_start
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:19.559123+00:00
-- url     : https://prove2.me/theorems/6f205af7-db04-5e41-8b16-14c78d6da4f6
-- title:
--   Lemma 18 of [Lig26]: $(x,s)=(l,\hat b-Al)$ is a feasible start for the penalised subproblem
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ with $\|A\|_\infty\le U$ (maximum absolute row sum), let $l\le u$ in $\mathbb Z^n$, and let $\hat b\in\mathbb Z^m$. Then the pair
--
--   $$x=l,\qquad s=\hat b-Al$$
--
--   is a feasible point of the penalised subproblem in the proof of Lemma 18 of [Lig26]:
--
--   1. $Ax+s=\hat b$;
--   2. $l\le x\le u$;
--   3. $s$ satisfies the slack bounds $\hat b-Al-U\|u-l\|_\infty\mathbf 1\le s\le\hat b-Al+U\|u-l\|_\infty\mathbf 1$ imposed on the subproblem.
--
--   This is the initial feasible solution handed to the optimisation oracle $T_{\mathrm{opt}}$ for every comparison, and it also shows the subproblem is never infeasible, so the value function $h$ is finite. The source states the starting point as "$x=Al$, $s=\hat b-Al$" on p. 22; the correct first component is $x=l$, as stated earlier on p. 21.
--
--   **Formalization Note** $\|u-l\|_\infty$ is `Finset.univ.sup fun j => (u j - l j).natAbs`; the row-sum bound is $\sum_j|A_{ij}|\le U$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, pp. 21-22, proof of Lemma 18 (= Lemma 6 of Koutecký–Lassota–Ligthart): 'the integral system Ax + s = b̂, l ≤ x ≤ u always has at least one feasible solution: x = l, s = b̂ − Al' and '... we may restrict b̂ − Al − (U∥u − l∥∞)·1 ≤ s ≤ b̂ − Al + (U∥u − l∥∞)·1 ... Note that x = Al, s = b̂ − Al is a trivial initial feasible solution to the subproblem' (the second occurrence should read x = l).

import Mathlib

namespace FourBlockIP.Lemma6

theorem trivial_feasible_start {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (l u : Fin n → ℤ) (hlu : ∀ j, l j ≤ u j)
    (bhat : Fin m → ℤ) (U : ℤ) (hU : ∀ i, ∑ j, |A i j| ≤ U) :
    let x : Fin n → ℤ := l
    let s : Fin m → ℤ := bhat - A.mulVec l
    let D : ℤ := ((Finset.univ.sup fun j => (u j - l j).natAbs : ℕ) : ℤ)
    A.mulVec x + s = bhat ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ i, bhat i - A.mulVec l i - U * D ≤ s i ∧ s i ≤ bhat i - A.mulVec l i + U * D) := by sorry

end FourBlockIP.Lemma6
