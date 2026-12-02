-- Prove2me | Theorems.hex_9c.hex_76.Thm_GPhNGIDiffusion_EMError_stein_solution_hoelder
-- name    : GPhNGIDiffusion.EMError.stein_solution_hoelder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:47:53.542161+00:00
-- url     : https://prove2.me/theorems/9c76f17f-0a92-5b5e-b2f0-95afb4f5e960
-- title:
--   Stein solution: linear growth and Hölder continuity $|f(x)-f(z)|\le C(1+|x|+|z|)|x-z|^\beta$
-- statement:
--   Linear growth and Hölder continuity of the solution of the Stein equation (2.1), uniformly over $1$-Lipschitz test functions.
--
--   Let $(P_t)_{t\ge0}$ be the transition function of the limiting diffusion $dX_t=g(X_t)\,dt+\sigma\,dB_t$ of the $G/Ph/n+GI$ model (piecewise-linear drift $g$, uniformly elliptic $\sigma$), let $\mu$ be an invariant probability measure, and for a function $h:\mathbb R^d\to\mathbb R$ let
--   $$
--   f_h(x)=-\int_0^\infty\big(P_th(x)-\mu(h)\big)\,dt
--   $$
--   be the solution of the Stein equation $\mathcal A f=h-\mu(h)$. There are constants $C>0$ and $\beta\in(0,1]$ such that for every $h$ with $|h(x)-h(y)|\le|x-y|$ and all $x,z\in\mathbb R^d$,
--   $$
--   |f_h(x)|\le C(1+|x|),\qquad |f_h(x)-f_h(z)|\le C\,(1+|x|+|z|)\,|x-z|^{\beta}.
--   $$
--
--   The first bound is the first estimate of (2.2) in Lemma 2.2. The Hölder bound is the starting point of the regularity argument for $f_h$: it is the a priori continuity that lets one write $f_h$ through the Gaussian (heat) semigroup of the constant-coefficient part of the generator and then bootstrap to $C^2$ with the estimates (2.2)–(2.3).
--
--   **Formalization Note** Here $f_h$ is `steinSolution P μ h`, defined by the improper integral over $t>0$. The exponent $\beta$ comes from interpolating the synchronous-coupling bound $|P_th(x)-P_th(z)|\le e^{Lt}|x-z|$ with the exponential decay $|P_th(x)-\mu(h)|\le C(1+|x|)e^{-ct}$.
-- source:
--   Jin, Pang, Xu, Xu (2022), An approximation to the invariant measure of the limiting diffusion of G/Ph/n+GI queues in the Halfin-Whitt regime and related asymptotics, arXiv:2209.07361v1, Lemma 2.2, p. 9: first estimate |f(x)| ≤ C(1+|x|) of (2.2), and the continuity of f underlying the regularity statement (the paper refers to Gurvich 2014, Theorem 4.1).

import Mathlib
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.EMError

theorem stein_solution_hoelder {d : ℕ} (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ ∀ h : EthierKurtz.SDEState d → ℝ, IsLip1 h →
      (∀ x, |steinSolution P μ h x| ≤ C * (1 + ‖x‖)) ∧
      ∀ x z, |steinSolution P μ h x - steinSolution P μ h z| ≤
        C * (1 + ‖x‖ + ‖z‖) * ‖x - z‖ ^ β := by sorry

end GPhNGIDiffusion.EMError
