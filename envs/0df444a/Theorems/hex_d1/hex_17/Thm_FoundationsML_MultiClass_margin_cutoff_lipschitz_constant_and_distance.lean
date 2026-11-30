-- Prove2me | Theorems.hex_d1.hex_17.Thm_FoundationsML_MultiClass_margin_cutoff_lipschitz_constant_and_distance
-- name    : FoundationsML.MultiClass.margin_cutoff_lipschitz_constant_and_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:26:16.994211+00:00
-- url     : https://prove2.me/theorems/d1175770-ff1c-577f-9e9c-5fb3d738f6d3
-- title:
--   Margin cut-offs $\varphi_k,\varphi'_{k+1}$: Lipschitz constant $\frac2\delta\sqrt{r_k/\varepsilon}$ and empirical $L_2$ contraction (Koltchinskii–Panchenko, Thm 6)
-- statement:
--   This theorem records the properties of the piecewise-linear cut-off functions $\varphi_k,\varphi'_{k+1}$ in Koltchinskii and Panchenko's proof of Theorem 6, including their Lipschitz constant and the resulting bound on empirical $L_2$ distances.
--
--   Let $\delta,\varepsilon>0$ and let $r_0,r_1,\dots>0$ be the variance levels. Set
--   $$
--   \gamma_i=\sqrt{\varepsilon/r_i},\qquad\delta_i=\delta\Big(1-\sum_{j<i}\gamma_j\Big),\qquad\delta_{i,\frac12}=\tfrac12(\delta_i+\delta_{i+1}).
--   $$
--   Fix $k$. Let $\varphi=\varphi_k$ be the continuous function equal to $1$ on $(-\infty,\delta_{k,\frac12}]$, to $0$ on $[\delta_k,\infty)$, and linear in between. Let $\varphi'=\varphi'_{k+1}$ equal $1$ on $(-\infty,\delta_{k+1}]$, $0$ on $[\delta_{k,\frac12},\infty)$, and be linear in between. Then:
--
--   1. $\varphi,\varphi'$ take values in $[0,1]$ and have the stated boundary values;
--   2. both ramps have width $\delta_k-\delta_{k,\frac12}=\delta_{k,\frac12}-\delta_{k+1}=\delta\gamma_k/2$;
--   3. both are Lipschitz with constant
--   $$
--   L=2(\delta_k-\delta_{k+1})^{-1}=\frac2\delta\sqrt{\frac{r_k}{\varepsilon}},
--   $$
--   that is, $|\varphi(x)-\varphi(y)|\le L|x-y|$, and similarly for $\varphi'$;
--   4. for every $n$ and all $x,y\in\mathbb R^n$,
--   $$
--   \frac1n\sum_{j=1}^n\big(\varphi(x_j)-\varphi(y_j)\big)^2\le L^2\cdot\frac1n\sum_{j=1}^n(x_j-y_j)^2 .
--   $$
--   In the application $x_j=f(X_j)$ and $y_j=g(X_j)$, so this reads $d_{P_n,2}(\varphi\circ f,\varphi\circ g)^2\le L^2d_{P_n,2}(f,g)^2$.
--
--   The last bound transfers metric entropy from $\mathcal F$ to the classes $\{\varphi_k\circ f\}$ with the rescaling $u\mapsto u/L$. That rescaling is the source of the argument $\delta\sqrt\varepsilon u/(2\sqrt{r})$ in the entropy integral (3.7).
--
--   **Formalization Note** The cut-offs are written explicitly as $\max\{0,\min\{1,(b-u)/(b-a)\}\}$ for a ramp from $a$ to $b$. The paper's $\varphi_{k-1},\varphi'_k$ with constant $2(\delta_{k-1}-\delta_k)^{-1}$ correspond to the index shift $k-1\mapsto k$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Theorem 6, pp. 12-14: definitions of phi_k, phi'_k, delta_k, delta_{k,1/2}; 'The Lipschitz norm of phi_{k-1} and phi'_k is bounded by L = 2(delta_{k-1} - delta_k)^{-1} = 2 delta^{-1} gamma_{k-1}^{-1} = (2/delta) sqrt(r_{k-1}/eps)' and d^2_{Pn,2}(phi_N o f, phi_N o g) <= ((2/delta) sqrt(r_N/eps))^2 d^2_{Pn,2}(f,g)

import Mathlib

namespace FoundationsML.MultiClass

theorem margin_cutoff_lipschitz_constant_and_distance (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (γ d dh : ℕ → ℝ) (hγ : ∀ i, γ i = Real.sqrt (ε / r i))
    (hd : ∀ i, d i = δ * (1 - ∑ j ∈ Finset.range i, γ j))
    (hdh : ∀ i, dh i = (d i + d (i + 1)) / 2) (k : ℕ) (φ φ' : ℝ → ℝ)
    (hφ : ∀ u, φ u = max 0 (min 1 ((d k - u) / (d k - dh k))))
    (hφ' : ∀ u, φ' u = max 0 (min 1 ((dh k - u) / (dh k - d (k + 1))))) :
    (∀ u, φ u ∈ Set.Icc (0:ℝ) 1) ∧ (∀ u, u ≤ dh k → φ u = 1) ∧ (∀ u, d k ≤ u → φ u = 0) ∧
    (∀ u, φ' u ∈ Set.Icc (0:ℝ) 1) ∧ (∀ u, u ≤ d (k + 1) → φ' u = 1) ∧
      (∀ u, dh k ≤ u → φ' u = 0) ∧
    (d k - dh k = δ * γ k / 2) ∧ (dh k - d (k + 1) = δ * γ k / 2) ∧
    (∀ x y, |φ x - φ y| ≤ 2 / δ * Real.sqrt (r k / ε) * |x - y|) ∧
    (∀ x y, |φ' x - φ' y| ≤ 2 / δ * Real.sqrt (r k / ε) * |x - y|) ∧
    (∀ (n : ℕ) (x y : Fin n → ℝ),
      (1 / (n : ℝ)) * ∑ j, (φ (x j) - φ (y j)) ^ 2 ≤
        (2 / δ * Real.sqrt (r k / ε)) ^ 2 * ((1 / (n : ℝ)) * ∑ j, (x j - y j) ^ 2)) := by sorry

end FoundationsML.MultiClass
