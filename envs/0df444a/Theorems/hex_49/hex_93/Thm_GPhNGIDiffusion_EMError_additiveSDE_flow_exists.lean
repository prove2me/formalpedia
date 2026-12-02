-- Prove2me | Theorems.hex_49.hex_93.Thm_GPhNGIDiffusion_EMError_additiveSDE_flow_exists
-- name    : GPhNGIDiffusion.EMError.additiveSDE_flow_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:02:32.143703+00:00
-- url     : https://prove2.me/theorems/49931cf9-b0d1-58ef-a521-657514a8504b
-- title:
--   Pathwise solution flow of $dX_t=b(X_t)\,dt+\sigma\,dB_t$ for Lipschitz $b$
-- statement:
--   Let $b:\mathbb R^d\to\mathbb R^d$ be globally Lipschitz, let $\sigma$ be a $d\times d$ real matrix, and let $B=(B_t(\omega))_{t\ge0,\,\omega\in\Omega}$ be a family of $\mathbb R^d$-valued paths, indexed by an arbitrary set $\Omega$, such that every path $t\mapsto B_t(\omega)$ is continuous. Then there is a family $X^x_t(\omega)$, $x\in\mathbb R^d$, $t\ge0$, $\omega\in\Omega$, such that for every starting point $x$ and every $\omega$ the path $t\mapsto X^x_t(\omega)$ is continuous and
--
--   $$
--   X^x_t(\omega)=x+\int_0^t b\big(X^x_s(\omega)\big)\,ds+\sigma B_t(\omega)\qquad\text{for all } t\ge 0.
--   $$
--
--   Because the noise in (1.1) is additive, this integral equation is the SDE $dX_t=g(X_t)\,dt+\sigma\,dB_t$ written path by path, with no stochastic integral. With $b=g$, the piecewise-linear (hence Lipschitz) drift of the model, the statement is the existence part of the remark on p. 3 of the paper that (1.1) has a solution $X^x$ from every starting point $x$. No probability measure is involved; measurability of $X^x_t$ is a separate matter.
--
--   **Formalization Note** The conclusion is `SolvesAdditiveSDE b σ B (X x) x` for every `x`, where the time integral is the interval integral $\int_0^t$ of $s\mapsto b(X_{\max(s,0)})$.
-- source:
--   Jin–Pang–Xu–Xu, arXiv:2209.07361v1, p. 3 ("for every x ∈ R^d, SDE (1.1) has a unique solution (X^x_t) starting from x"); proof by Picard iteration as for Lipschitz SDEs, e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, 2nd ed., Theorem 5.2.9.

import Mathlib
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion

open MeasureTheory
open scoped NNReal

namespace GPhNGIDiffusion.EMError

theorem additiveSDE_flow_exists {d : ℕ} {Ω : Type*}
    (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → EthierKurtz.SDEState d)
    (hB : ∀ ω, Continuous fun t => B t ω) :
    ∃ X : EthierKurtz.SDEState d → ℝ≥0 → Ω → EthierKurtz.SDEState d,
      ∀ x, SolvesAdditiveSDE b σ B (X x) x := by sorry

end GPhNGIDiffusion.EMError
