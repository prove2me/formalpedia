-- Prove2me | Theorems.hex_6c.hex_2e.Thm_IDPDilation_theorem_1_periodic_convexity
-- name    : IDPDilation.theorem_1_periodic_convexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:01:03.553057+00:00
-- url     : https://prove2.me/theorems/6c2e8cc0-696a-5f36-adf7-b2d96a82ef54
-- title:
--   Value functions of $\Delta$-bounded integer programs are periodically convex (Ligthart, Theorem 1; rational multipliers, finite objectives)
-- statement:
--   Let $m,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M$, depending only on $m$ and $\Delta$, with the following property. Let $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ be any constraint matrix, $r\in\mathbb Z^m$ any phase vector, and $f(x)=\sum_{j=1}^ng_j(x_j)$ any separable convex objective with convex $g_j:\mathbb R\to\mathbb R$. Let $z_1,\dots,z_k\in\mathbb Z^m$ and weights $w_1,\dots,w_k\in\mathbb Z_{\ge0}$ with $W=\sum_iw_i>0$ satisfy
--
--   $$\sum_{i=1}^kw_iz_i=0 ,$$
--
--   and let $x_i\in\mathbb Z^n$ satisfy $Ax_i=r+Mz_i$. Then for every $\varepsilon>0$ there is $\hat x\in\mathbb Z^n$ with $A\hat x=r$ and
--
--   $$W\,f(\hat x)\le\sum_{i=1}^kw_i\,f(x_i)+\varepsilon .$$
--
--   Equivalently, the value function
--
--   $$h(z)=\inf\{f(x):Ax=r+Mz,\ x\in\mathbb Z^n\}$$
--
--   satisfies the Jensen inequality $h\big(\sum_i\lambda_iz_i\big)\le\sum_i\lambda_ih(z_i)$ for all rational convex multipliers $\lambda_i=w_i/W$ with $\sum_i\lambda_iz_i=0$. Since $r$ is arbitrary, translating gives the same inequality at every integral barycenter. In this sense the value function $b\mapsto\min\{f(x):Ax=b,\ x\in\mathbb Z^n\}$ is convex on every residue class $r+M\mathbb Z^m$, with a period $M$ that is independent of $n$, $A$, $f$ and $r$.
--
--   **Formalization Note** The period is explicit: $M=2^\ell N$, where $N=K\cdot\mathrm{lcm}\{1,\dots,K\}$ with $K=(2(4m+1)\max(\Delta,1)+1)^m$ is the IDP dilation of Lemma 8, obtained via Lemma 9 with single-column blocks. Here $\ell=(2mB+1)^m$ with $B=(2G+1)^mG$ and $G=(2m\max(\Delta,1)+1)^m$. This $M$ is larger than the source's $2^{O((\sqrt m\Delta)^m)}$, and the bound on $M$ is not part of the statement. Convex extensibility is stated as the Jensen inequality for rational multipliers and real-valued objectives; the extension to real multipliers and extended-valued objectives is the remaining step of Lemma 17.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Theorem 1 (p. 4, restated and proved p. 19): Lemma 8 gives the IDP dilation N for {−Δ..Δ}^{m×n}; Lemma 17 with d = m and G = O(mΔ)^m gives the period M. Convex extensibility is expressed through the discrete Jensen inequality (9) for rational convex multipliers and finite separable convex objectives.

import Mathlib

open Matrix

namespace IDPDilation

theorem theorem_1_periodic_convexity (m Δ : ℕ) :
    ∃ M : ℕ, 0 < M ∧
    ∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
    ∀ (r : Fin m → ℤ) (k : ℕ) (w : Fin k → ℕ), 0 < ∑ i, w i →
    ∀ (x : Fin k → Fin n → ℤ) (z : Fin k → Fin m → ℤ), ∑ i, w i • z i = 0 →
    (∀ i, (fun a => ∑ j, A a j * x i j) = r + (M : ℤ) • z i) →
    ∀ (g : Fin n → ℝ → ℝ), (∀ j, ConvexOn ℝ Set.univ (g j)) → ∀ ε : ℝ, 0 < ε →
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      ((∑ i, w i : ℕ) : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, (w i : ℝ) * ∑ j, g j (x i j) + ε := by sorry

end IDPDilation
