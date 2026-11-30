-- Prove2me | Theorems.hex_cd.hex_58.Thm_GaussProcSparsify_Optimal_Euler_drift_bound
-- name    : GaussProcSparsify.Optimal.Euler.drift_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:39.337819+00:00
-- url     : https://prove2.me/theorems/cd587174-a631-5a31-b835-a8571fab8df7
-- title:
--   Uniform bound on the drift $m_t(\theta,\alpha)$ of the shift ODE
-- statement:
--   Let $I$ be a finite nonempty index set, $\beta>0$, points $p_r\in\mathbb R^n$, shifts $\alpha_r\in\mathbb R$ and directions $u_r\in\mathbb R^n$ ($r\in I$), and suppose $\|p_i-p_r\|_2\le D$ for all $i,r\in I$. Let $\omega_i(g)=e^{\beta(g\cdot p_i+\alpha_i)}/\sum_r e^{\beta(g\cdot p_r+\alpha_r)}$ and let
--   $$m_i=\frac{\mathbb E_{g\sim N(0,I_n)}[\omega_i(g)\,(g\cdot u_i)]}{\mathbb E_{g\sim N(0,I_n)}[\omega_i(g)]}$$
--   be the drift of the shift ODE (14). Then for every $i\in I$,
--   $$|m_i|\;\le\;\frac{\|u_i\|_2^2}{2}+\beta D\,\|u_i\|_2 .$$
--
--   This is the uniform boundedness of the vector field $F(\theta,\alpha)$ established on PDF pp. 14–15 (there with the bound $\varepsilon\beta D$); it is uniform in the shifts $\alpha$, which is what keeps the time-discretized shifts bounded.
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF pp. 14-15, Step 2 (Boundedness): |m_t(theta,alpha)| bounded uniformly

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.drift_bound {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (p : ι → Vec n) (α : ι → ℝ) (u : ι → Vec n) (D : ℝ)
    (hD : ∀ i r, ‖p i - p r‖ ≤ D) (i : ι) :
    |drift β p α u i| ≤ ‖u i‖ ^ 2 / 2 + β * D * ‖u i‖ := by sorry
