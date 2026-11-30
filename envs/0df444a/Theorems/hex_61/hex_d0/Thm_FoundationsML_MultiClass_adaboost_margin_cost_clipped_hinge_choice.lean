-- Prove2me | Theorems.hex_61.hex_d0.Thm_FoundationsML_MultiClass_adaboost_margin_cost_clipped_hinge_choice
-- name    : FoundationsML.MultiClass.adaboost_margin_cost_clipped_hinge_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:28.620208+00:00
-- url     : https://prove2.me/theorems/61d0b0f3-88e8-559c-8887-0afa63b9e7ca
-- title:
--   Choice of $\varphi$ for AdaBoost in Theorem 12: $\varphi(yF/(\delta A))\le e^{-yF}$ needs $\varphi\equiv1$ on $(-\infty,0]$ (Koltchinskii–Panchenko)
-- statement:
--   In their AdaBoost example after Theorem 12, Koltchinskii and Panchenko take a nonincreasing $1$-Lipschitz function $\varphi$ with $\varphi\ge\mathbf 1_{(-\infty,0]}$ and $\varphi(u)\le e^{-u}$. Write $A=\sum_k\alpha_k>0$ for the total weight and $z=y\sum_k\alpha_kh_k(x)$ for the unnormalized margin, so that $|z|\le A$. With $\delta=A^{-1}\wedge1$ they assert
--   $$
--   \varphi\Big(\frac{z}{\delta A}\Big)\le\varphi(z)\le e^{-z}.
--   $$
--   This turns $P_n\varphi(\tilde f_S/\delta)$ into the empirical exponential loss $\prod_k2\sqrt{e_k(1-e_k)}$. We show that the assertion holds for the natural choice of $\varphi$ but not for every function with the listed properties.
--
--   1. **(the clipped hinge works)** Let $\varphi_0(u)=\max\{0,\min\{1,1-u\}\}$. Then $\varphi_0$ is nonincreasing and $1$-Lipschitz, $\varphi_0\ge\mathbf 1_{(-\infty,0]}$, and $\varphi_0(u)\le e^{-u}$ for all $u$. Moreover, for every $A>0$ and every real $z$,
--   $$
--   \varphi_0\Big(\frac{z}{\delta A}\Big)\le\varphi_0(z)\le e^{-z},\qquad\delta=\min\{A^{-1},1\}.
--   $$
--   2. **(the listed properties alone do not suffice)** There is a nonincreasing $1$-Lipschitz $\varphi$ with $\mathbf 1_{(-\infty,0]}\le\varphi$ and $\varphi(u)\le e^{-u}$, together with $A>0$ and $|z|\le A$, such that
--   $$
--   \varphi\Big(\frac z{\delta A}\Big)>e^{-z}.
--   $$
--
--   The point is that $\delta A=\min\{1,A\}\le1$. Dividing by $\delta A$ pushes negative margins further left, so the comparison needs $\varphi$ to be constant on $(-\infty,0]$. The function $\varphi(u)=\max\{0,1-u\}$ with $A=1/100$ and $z=-1/100$ is an example: it has the listed properties, but $\varphi(-1)=2>e^{1/100}$.
--
--   **Formalization Note** The indicator $\mathbf 1_{(-\infty,0]}(u)$ is written `if u ≤ 0 then 1 else 0`, and $\delta A$ is `min (1 / A) 1 * A`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6 (AdaBoost example after Theorem 12), pp. 26-27: choose a decreasing phi with phi >= I_(-inf,0], L(phi) = 1, phi(u) <= e^{-u}; with delta := 1/(sum alpha_k) min 1 one checks phi(y sum alpha_k h_k(x) / (delta sum alpha_k)) <= phi(y sum alpha_k h_k(x)) <= exp(-y sum alpha_k h_k(x))

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_margin_cost_clipped_hinge_choice :
    (∀ ϕ₀ : ℝ → ℝ, (∀ u, ϕ₀ u = max 0 (min 1 (1 - u))) →
      Antitone ϕ₀ ∧ LipschitzWith 1 ϕ₀ ∧ (∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ ϕ₀ u) ∧
      (∀ u, ϕ₀ u ≤ Real.exp (-u)) ∧
      ∀ A : ℝ, 0 < A → ∀ z : ℝ, ϕ₀ (z / (min (1 / A) 1 * A)) ≤ ϕ₀ z ∧ ϕ₀ z ≤ Real.exp (-z)) ∧
    ∃ ϕ : ℝ → ℝ, Antitone ϕ ∧ LipschitzWith 1 ϕ ∧ (∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ ϕ u) ∧
      (∀ u, ϕ u ≤ Real.exp (-u)) ∧
      ∃ A z : ℝ, 0 < A ∧ |z| ≤ A ∧ Real.exp (-z) < ϕ (z / (min (1 / A) 1 * A)) := by sorry

end FoundationsML.MultiClass
