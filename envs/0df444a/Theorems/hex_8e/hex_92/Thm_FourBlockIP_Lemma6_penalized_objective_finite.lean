-- Prove2me | Theorems.hex_8e.hex_92.Thm_FourBlockIP_Lemma6_penalized_objective_finite
-- name    : FourBlockIP.Lemma6.penalized_objective_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:24:52.600394+00:00
-- url     : https://prove2.me/theorems/8e9226a8-c308-5e73-9e66-be3186d84606
-- title:
--   The penalized objective $\bar f(x,s)=f(x)+\alpha\|s\|_1+\xi(x)$ makes the value function (8) finite (Koutecký–Lassota–Ligthart, discussion of Lemma 6)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$, let $l,u\in\mathbb Z^n$ with $l\le u$, let $f(x)=\sum_{j=1}^ng_j(x_j)$ be separable convex with convex $g_j:\mathbb R\to\mathbb R$, and let $\alpha>0$. Consider the penalized objective on $(x,s)\in\mathbb R^{n}\times\mathbb R^m$,
--
--   $$\bar f(x,s)=f(x)+\delta(s)+\xi(x),\qquad \delta(s)=\alpha\|s\|_1,\qquad \xi(x)=\begin{cases}0,&l\le x\le u,\\+\infty,&\text{otherwise}.\end{cases}$$
--
--   Then $\bar f$ is a separable convex function with values in $\mathbb R\cup\{+\infty\}$, and the value function (8) of the augmented matrix $[A\ I]$,
--
--   $$b\longmapsto\min\{\bar f(x,s):[A\ I]\tbinom{x}{s}=b,\ x\in\mathbb Z^n,\ s\in\mathbb Z^m\},$$
--
--   is finite (neither $+\infty$ nor $-\infty$) for every $b\in\mathbb Z^m$.
--
--   In the algorithm behind Lemma 6, the slack variables $s$ give a high but finite cost to infeasible subproblems $Ax=b'$, $l\le x\le u$. This shows that the convexity hypothesis on (5) is only needed for objectives whose value function (8) is finite everywhere, which is how Lemma 7 can rely on integer midpoint convexity (via Lemma 1).
--
--   **Formalization Note** $\bar f$ is given as a `SepConvexExt (n+m)` (coordinates $1,\dots,n$ carry $g_j$ plus the indicator of $[l_j,u_j]$, coordinates $n+1,\dots,n+m$ carry $\alpha|s_i|$) together with an explicit formula for its value; finiteness is the platform's `EverywhereFinite (augment A) fbar`, i.e. the value function at every right-hand side $b$ is a real number.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 8, background of Lemma 6 (Lemma 18 of [Lig26]): 'The particular choice of f for (5) in [Lig26] is given by f(x,s) = f(x) + δ(s) + ξ(x), where ... δ(s) = α·‖s‖_1 for α > 0, and ξ(x) is the indicator function that is 0 if l ≤ x ≤ u and ∞ otherwise. The combination of δ ≥ 0 and ξ, which bounds the effective domain of x, guarantees that h > −∞. Additionally, since we may assume that l ≤ u, the system [A, I]x = b always has one solution (l, b − Al) with finite objective value, which guarantees that h < ∞. ... the value function (8) is finite on the entirety of Z^m.'

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace FourBlockIP.Lemma6

open FourBlockIP.FPT

theorem penalized_objective_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (l u : Fin n → ℤ)
    (hlu : ∀ j, l j ≤ u j) (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (α : ℝ) (hα : 0 < α) :
    ∃ fbar : SepConvexExt (n + m),
      (∀ x : Fin (n + m) → ℝ, fbar.eval x =
        if ∀ j : Fin n, (l j : ℝ) ≤ x (Fin.castAdd m j) ∧ x (Fin.castAdd m j) ≤ (u j : ℝ) then
          (((∑ j : Fin n, g j (x (Fin.castAdd m j))) + α * ∑ i : Fin m, |x (Fin.natAdd n i)| : ℝ) : EReal)
        else ⊤) ∧
      EverywhereFinite (augment A) fbar := by sorry

end FourBlockIP.Lemma6
