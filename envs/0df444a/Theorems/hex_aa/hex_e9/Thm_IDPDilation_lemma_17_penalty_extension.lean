-- Prove2me | Theorems.hex_aa.hex_e9.Thm_IDPDilation_lemma_17_penalty_extension
-- name    : IDPDilation.lemma_17_penalty_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:37.224165+00:00
-- url     : https://prove2.me/theorems/aae9d2ad-bce2-5ea0-a1ec-906a95f5329e
-- title:
--   Lemma 17: extending $f_j$ with a large slope $S$ keeps convexity and penalizes infeasibility
-- statement:
--   Let $L,R\in\mathbb Z^n$ with $L\le R$, and for each $j$ let $f_j$ be a nonnegative function on the integers of $[L_j,R_j]$ that is discretely convex there: $2f_j(t)\le f_j(t-1)+f_j(t+1)$ for $L_j<t<R_j$. Let $S$ be a slope that
--
--   1. bounds all increments, $|f_j(t+1)-f_j(t)|\le S$ for $L_j\le t<R_j$, and
--   2. exceeds every value of the separable function on the box, $\sum_jf_j(y_j)<S$ for all integer $y\in[L,R]$.
--
--   Extend each $f_j$ linearly with slope $S$ outside its domain:
--
--   $$\tilde f_j(t)=\begin{cases}f_j(L_j)+S\,(L_j-t),&t<L_j,\\ f_j(t),&L_j\le t\le R_j,\\ f_j(R_j)+S\,(t-R_j),&t>R_j.\end{cases}$$
--
--   Then
--
--   1. each $\tilde f_j$ is discretely convex on all of $\mathbb Z$: $2\tilde f_j(t)\le\tilde f_j(t-1)+\tilde f_j(t+1)$ for every $t\in\mathbb Z$, and
--   2. every integer point outside the box is worse than every integer point inside: if $y\in[L,R]$ and $x\notin[L,R]$, then $\sum_j\tilde f_j(y_j)<\sum_j\tilde f_j(x_j)$.
--
--   This is the construction in the proof of Lemma 17 of Ligthart: 'We now construct an alternative separable convex function $\tilde f$ that is finite everywhere … for some large slope $S$ … We pick $S$ sufficiently large so that each $\tilde f_j$ is convex and so that for any points $x,y\in\mathbb Z^n$ for which $f(y)<\infty$, but $f(x)=\infty$, we have that $\tilde f(y)<\tilde f(x)$.' Here $f_j(x_j)=\infty$ exactly when $x_j\notin[L_j,R_j]$.
--
--   **Formalization Note** The functions are evaluated at integer points only, which is where the argument uses them; convexity is the discrete midpoint inequality. The extension $\tilde f$ is given as a function together with its defining equation.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 18: definition of f̃_j(x_j) = f_j(x_j) on [L_j,R_j], f_j(L_j)+S(L_j−x_j) for x_j<L_j, f_j(R_j)+S(x_j−R_j) for x_j>R_j; 'We pick S sufficiently large so that each f̃_j is convex and so that for any points x, y in Z^n for which f(y) < ∞, but f(x) = ∞, we have that f̃(y) < f̃(x).'

import Mathlib

namespace IDPDilation

theorem lemma_17_penalty_extension {n : ℕ} (L R : Fin n → ℤ) (hLR : ∀ j, L j ≤ R j)
    (f : Fin n → ℤ → ℝ) (hf0 : ∀ j t, L j ≤ t → t ≤ R j → 0 ≤ f j t)
    (hconv : ∀ j t, L j < t → t < R j → 2 * f j t ≤ f j (t - 1) + f j (t + 1))
    (S : ℝ) (hslope : ∀ j t, L j ≤ t → t < R j → |f j (t + 1) - f j t| ≤ S)
    (hbig : ∀ y : Fin n → ℤ, (∀ j, L j ≤ y j ∧ y j ≤ R j) → ∑ j, f j (y j) < S)
    (ft : Fin n → ℤ → ℝ)
    (hft : ∀ j t, ft j t = if t < L j then f j (L j) + S * ((L j - t : ℤ) : ℝ)
      else if R j < t then f j (R j) + S * ((t - R j : ℤ) : ℝ) else f j t) :
    (∀ j t, 2 * ft j t ≤ ft j (t - 1) + ft j (t + 1)) ∧
    (∀ y x : Fin n → ℤ, (∀ j, L j ≤ y j ∧ y j ≤ R j) → ¬ (∀ j, L j ≤ x j ∧ x j ≤ R j) →
      ∑ j, ft j (y j) < ∑ j, ft j (x j)) := by
  sorry

end IDPDilation
