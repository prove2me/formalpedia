-- Prove2me | Theorems.hex_7e.hex_51.Thm_GPhNGIDiffusion_OccupationCLT_bismut_deterministic
-- name    : GPhNGIDiffusion.OccupationCLT.bismut_deterministic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:00:35.542752+00:00
-- url     : https://prove2.me/theorems/7e51344a-6697-5096-b8e9-357566257bfe
-- title:
--   Bismut's formula for a deterministic direction $v=\varepsilon^{-1}c\,1_{[0,\varepsilon]}$
-- statement:
--   Let $B$ be a standard $d$-dimensional Brownian motion, fix $\varepsilon>0$ and $c\in\mathbb R^d$, and consider the Cameron–Martin direction
--
--   $$
--   \mathbb V(t)=\int_0^t v(s)\,ds=\frac{t\wedge\varepsilon}{\varepsilon}\,c,\qquad v=\varepsilon^{-1}c\,1_{[0,\varepsilon]} .
--   $$
--
--   Let $F$ be a bounded measurable functional, $|F|\le K$, of the stopped path $B^{\varepsilon}=(B_{t\wedge\varepsilon})_{t\ge0}$, and assume that $\delta\mapsto F(w+\delta\mathbb V)$ is continuous for every continuous path $w$. Then
--
--   $$
--   G(\delta)=\mathbb E\big[F(B^{\varepsilon}+\delta\mathbb V)\big]
--   $$
--
--   is differentiable at every $\delta_0\in\mathbb R$, with
--
--   $$
--   G'(\delta_0)=\frac1\varepsilon\,\mathbb E\Big[F(B^{\varepsilon}+\delta_0\mathbb V)\,\langle c,B_\varepsilon\rangle\Big]
--   =\mathbb E\Big[F(B^{\varepsilon}+\delta_0\mathbb V)\int_0^\varepsilon\langle v(s),dB_s\rangle\Big],
--   \qquad |G'(\delta_0)|\le \frac{K\,|c|}{\sqrt\varepsilon}.
--   $$
--
--   This is Bismut's formula (3.9) $\mathbb E[D_{\mathbb V}F_t(B)]=\mathbb E[F_t(B)\int_0^t\langle v(s),dB_s\rangle]$ for the deterministic direction $v=\varepsilon^{-1}c\,1_{[0,\varepsilon]}$, in the integrated form that needs no differentiability of $F$. It is the integration-by-parts step in the gradient estimates for the semigroup of the limiting diffusion: choosing $c=\sigma^{-1}u$ turns a perturbation $u$ of the initial condition into a perturbation of the noise.
--
--   **Formalization Note** Paths are functions $\mathbb R_{\ge0}\to\mathbb R^d$ with the product $\sigma$-algebra. The perturbed path is $t\mapsto B_{t\wedge\varepsilon}+\delta\,\frac{t\wedge\varepsilon}{\varepsilon}\,c$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Section 3.2.2 'Bismut's formula of Malliavin calculus for the mollified diffusion', eq. (3.9) (e:BisFor), specialized to v(s) = c/epsilon on [0, epsilon].

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem bismut_deterministic {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d) (hB : EthierKurtz.IsStandardBrownian P B)
    (ε : ℝ≥0) (hε : 0 < ε) (c : E d) (F : (ℝ≥0 → E d) → ℝ) (hF : Measurable F) (K : ℝ)
    (hK : ∀ w, |F w| ≤ K)
    (hFc : ∀ w : ℝ≥0 → E d, Continuous w →
      Continuous fun δ : ℝ => F (fun t => w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c))
    (δ₀ : ℝ) :
    HasDerivAt
      (fun δ : ℝ => ∫ ω, F (fun t => B (min t ε) ω + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) ∂P)
      ((∫ ω, F (fun t => B (min t ε) ω + (δ₀ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) *
        inner ℝ c (B ε ω) ∂P) / ε) δ₀ ∧
    |(∫ ω, F (fun t => B (min t ε) ω + (δ₀ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) *
        inner ℝ c (B ε ω) ∂P) / ε| ≤ K * ‖c‖ / Real.sqrt ε := by sorry

end GPhNGIDiffusion.OccupationCLT
