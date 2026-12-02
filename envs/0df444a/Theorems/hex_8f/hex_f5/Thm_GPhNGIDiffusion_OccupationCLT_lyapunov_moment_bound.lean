-- Prove2me | Theorems.hex_8f.hex_f5.Thm_GPhNGIDiffusion_OccupationCLT_lyapunov_moment_bound
-- name    : GPhNGIDiffusion.OccupationCLT.lyapunov_moment_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:51:47.748165+00:00
-- url     : https://prove2.me/theorems/8ff53e80-c698-598d-a623-224ea6e02691
-- title:
--   Lyapunov moment bound $\mathbb E W(X_t^x)\le e^{-ct}W(x)+\frac{k}{c}(1-e^{-ct})$
-- statement:
--   This is the Lyapunov moment estimate (A.10) of Lemma A.2, stated for an abstract Lyapunov function.
--
--   Let $(X^x_t)_{t\ge0}$ be the limiting diffusion
--   $$dX_t=g(X_t)\,dt+\sigma\,dB_t,\qquad X_0=x,$$
--   and let $\mathcal A$ be its generator (1.4). Let $W:\mathbb R^d\to[0,\infty)$ satisfy the following.
--
--   1. $W$ is $C^2$.
--   2. $W$ is coercive: every sublevel set $\{W\le R\}$ is bounded.
--   3. $W$ has polynomial growth: $W(y)\le C_W(1+|y|^m)$ for some $m\ge1$.
--   4. $W$ satisfies the Lyapunov drift condition
--   $$\mathcal A W(y)\le -c\,W(y)+k\qquad\text{for all }y\in\mathbb R^d,$$
--   with constants $c>0$ and $k\ge0$.
--
--   Then for every starting point $x$ and every $t\ge0$, the random variable $W(X^x_t)$ is integrable and
--   $$\mathbb E\,W(X^x_t)\le e^{-ct}\,W(x)+\frac{k}{c}\bigl(1-e^{-ct}\bigr).$$
--
--   In the paper this bound is applied to $W=V^{\ell}$, where $V$ is the Dieker–Gao Lyapunov function of (A.4). It gives the uniform-in-time moment bounds $\sup_{t}\mathbb E|X^x_t|^{2\ell}\le C(1+|x|^{2\ell})$ used throughout Section 3, and the moment bounds of invariant measures.
--
--   **Formalization Note** Coercivity is stated as: for every $R$ there is $r$ with $W(y)\le R\Rightarrow|y|\le r$. The generator is `Model.gen` from the definition `GPhNGIDiffusion_OccupationCLT_Generator`.
-- source:
--   Jin, Pang, Xu, Xu (2022), arXiv:2209.07361v1, Appendix A, Lemma A.2 (lem:AV2), estimate (A.10) (e:Vm), from the Lyapunov condition (A.9) (e:AV)

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem lyapunov_moment_bound {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X)
    (W : E d → ℝ) (hW : ContDiff ℝ 2 W) (hW0 : ∀ y, 0 ≤ W y)
    (hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, W y ≤ R → ‖y‖ ≤ r)
    (m : ℕ) (hm : 1 ≤ m) (Cw : ℝ) (hpoly : ∀ y, W y ≤ Cw * (1 + ‖y‖ ^ m))
    (c k : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hgen : ∀ y, M.gen W y ≤ -c * W y + k)
    (x : E d) (t : ℝ≥0) :
    Integrable (fun ω => W (X x t ω)) P ∧
      ∫ ω, W (X x t ω) ∂P ≤
        Real.exp (-c * t) * W x + k / c * (1 - Real.exp (-c * t)) := by sorry

end GPhNGIDiffusion.OccupationCLT
