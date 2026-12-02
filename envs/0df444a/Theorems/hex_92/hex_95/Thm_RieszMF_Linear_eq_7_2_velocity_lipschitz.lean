-- Prove2me | Theorems.hex_92.hex_95.Thm_RieszMF_Linear_eq_7_2_velocity_lipschitz
-- name    : RieszMF.Linear.eq_7_2_velocity_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:12:33.08792+00:00
-- url     : https://prove2.me/theorems/9295dc24-0907-5979-8a0b-b93f316f1573
-- title:
--   (7.2) — the velocity $u=\mathbb M\nabla\mathsf g*\mu$ is Lipschitz with constant $\lesssim\|\mu\|_{L^1}^{1-\frac{s+2}{d}}\|\mu\|_{L^\infty}^{\frac{s+2}{d}}$
-- statement:
--   Let $d\ge3$, $0\le s<d-2$, let $\mathbb M$ be any real $d\times d$ matrix, and let $\mathsf g$ satisfy assumption (iv) at order $s$: $\mathsf g$ is smooth on $\mathbb R^d\setminus\{0\}$ and $|\nabla^{\otimes k}\mathsf g(x)|\le C_k(|x|^{-(s+k)}+|\log|x||\mathbf 1_{s=k=0})$ for $x\neq0$. For a density $\mu\in L^1(\mathbb R^d)\cap L^\infty(\mathbb R^d)$ consider the velocity field
--   $$
--   u(x)=(\mathbb M\nabla\mathsf g*\mu)(x)=\int_{\mathbb R^d}\mu(z)\,\mathbb M\nabla\mathsf g(x-z)\,dz .
--   $$
--   There is a constant $C\ge0$, depending only on $d,s,\mathbb M$ and the constants of (iv), such that for every such $\mu$:
--
--   1. for every $y$ the integral defining $u(y)$ converges absolutely, and
--   2. $u$ is Lipschitz, with
--   $$
--   |u(x)-u(y)|\le C\,\|\mu\|_{L^1}^{1-\frac{s+2}{d}}\,\|\mu\|_{L^\infty}^{\frac{s+2}{d}}\,|x-y|\qquad\text{for all }x,y\in\mathbb R^d .
--   $$
--
--   This is the bound (7.2), $\|\nabla u^\kappa\|_{L^\infty}\le C\|\mu^\kappa\|_{L^\infty}^{\frac{s+2}{d}}$ for probability densities, which the Gronwall argument of Section 7.1 feeds into the commutator estimate (Proposition 5.7, whose vector field must be Lipschitz). It is the case $k=2$ of Remark 2.5 applied to $\nabla u=\mathbb M\nabla^{\otimes2}\mathsf g*\mu$, written in the Lipschitz form that avoids differentiating under a singular integral.
--
--   **Formalization Note.** The velocity is the platform's `velocity M g μ`, a Bochner integral; item 1 shows it is not a junk value. The factor $\|\mu\|_{L^1}^{1-\frac{s+2}{d}}$ equals $1$ for probability densities, which recovers (7.2) as printed.
-- source:
--   Rosenzweig & Serfaty, Global-in-time mean-field convergence for singular Riesz-type diffusive flows, arXiv:2108.09878v1, p. 36, Section 7.1, eq. (7.2) (via Remark 2.5, (2.9), p. 10, with k = 2)

import Mathlib
import Definitions.hex_18.hex_4f.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian

namespace RieszMF.Linear

theorem eq_7_2_velocity_lipschitz (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < d - 2)
    (M : Matrix (Fin d) (Fin d) ℝ) (g : E d → ℝ) (hg : AssumpIV d s g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : E d → ℝ, MemLp μ 1 volume → MemLp μ ⊤ volume →
      (∀ y : E d, Integrable (fun z => μ z • Matrix.toEuclideanLin M (gradient g (y - z))) volume) ∧
      ∀ x y : E d, ‖velocity M g μ x - velocity M g μ y‖ ≤
        C * lpNorm μ 1 ^ (1 - (s + 2) / d) * lpNorm μ ⊤ ^ ((s + 2) / d) * ‖x - y‖ := by sorry

end RieszMF.Linear
