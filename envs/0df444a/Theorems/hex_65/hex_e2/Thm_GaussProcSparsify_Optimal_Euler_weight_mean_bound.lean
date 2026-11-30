-- Prove2me | Theorems.hex_65.hex_e2.Thm_GaussProcSparsify_Optimal_Euler_weight_mean_bound
-- name    : GaussProcSparsify.Optimal.Euler.weight_mean_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:39.493845+00:00
-- url     : https://prove2.me/theorems/65e2f9e7-8697-5d0d-9628-b7e3cde005da
-- title:
--   Mean bound for Gaussian tilts with log-Lipschitz weights
-- statement:
--   Let $\gamma_n=N(0,I_n)$, let $w:\mathbb R^n\to(0,1]$ be measurable, and suppose that for some $L\in\mathbb R$
--   $$w(x+y)\le w(x)\,e^{L\|y\|_2}\qquad\text{for all }x,y\in\mathbb R^n .$$
--   Then for every $u\in\mathbb R^n$ the mean of $g\cdot u$ under the tilted law $d\mu\propto w\,d\gamma_n$ satisfies
--   $$\left|\frac{\mathbb E_{\gamma_n}[w(g)\,(g\cdot u)]}{\mathbb E_{\gamma_n}[w(g)]}\right|\;\le\;\frac{\|u\|_2^2}{2}+L\,\|u\|_2 .$$
--
--   This is the uniform bound on the vector field $F_t(\theta,\alpha)=m_t(\theta,\alpha)$ of the shift ODE (PDF pp. 14–15, "Boundedness"); the paper derives $|m_t|\le\varepsilon\beta D$ by Gaussian integration by parts, while here the bound comes from the Gaussian shift identity $\mathbb E[w(g)e^{\lambda g\cdot u}]=e^{\lambda^2\|u\|^2/2}\,\mathbb E[w(g+\lambda u)]$ and Jensen's inequality.
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF pp. 14-15, Step 2 (Boundedness of the vector field F)

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.weight_mean_bound {n : ℕ} (w : Vec n → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 < w x) (hw1 : ∀ x, w x ≤ 1) (L : ℝ)
    (hL : ∀ x y : Vec n, w (x + y) ≤ w x * Real.exp (L * ‖y‖)) (u : Vec n) :
    |(∫ g, w g * inner ℝ g u ∂gaussian n) / (∫ g, w g ∂gaussian n)| ≤
      ‖u‖ ^ 2 / 2 + L * ‖u‖ := by sorry
