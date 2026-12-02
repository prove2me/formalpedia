-- Prove2me | Theorems.hex_be.hex_30.Thm_GPhNGIDiffusion_EMError_stein_exp_decay
-- name    : GPhNGIDiffusion.EMError.stein_exp_decay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:12:27.179405+00:00
-- url     : https://prove2.me/theorems/be30f059-a983-5dc0-816d-534edd9954cb
-- title:
--   Exponential decay of $P_th-\mu(h)$ with linear weight $C(1+|x|)e^{-ct}$
-- statement:
--   Exponential convergence of $P_th$ to $\mu(h)$ with a **linear** weight, uniformly over $1$-Lipschitz test functions.
--
--   Let $(P_t)_{t\ge0}$ be the transition function of the limiting diffusion
--   $$dX_t=g(X_t)\,dt+\sigma\,dB_t$$
--   of a $G/Ph/n+GI$ model (piecewise-linear drift $g$, uniformly elliptic $\sigma$), and let $\mu$ be an invariant probability measure. There are constants $C,c>0$ such that for every function $h:\mathbb R^d\to\mathbb R$ with $|h(x)-h(y)|\le|x-y|$, every $x\in\mathbb R^d$ and every $t\ge0$,
--   $$
--   \Big|\int h\,dP_t(x,\cdot)-\int h\,d\mu\Big|\le C\,(1+|x|)\,e^{-ct}.
--   $$
--
--   This is the estimate behind the linear growth bound $|f(x)|\le C(1+|x|)$ for the solution $f=-\int_0^\infty(P_th-\mu(h))\,dt$ of the Stein equation in Lemma 2.2: integrating it in $t$ gives that bound directly. Compared with Lemma A.1, which controls $d_W(P_t^*\delta_x,\mu)$ by $C(1+V(x))e^{-ct}$ with the quadratic Lyapunov function $V$, the weight here is only linear in $|x|$.
--
--   **Formalization Note** The proof applies Harris' theorem to the skeleton $P_{T_0}$ with the Lyapunov function $W=\sqrt{1+V}$, where $V$ is the Lyapunov function (A.4) of the paper: by the moment bound (A.8) and the inequality $\sqrt u\le u/(2\lambda)+\lambda/2$, $P_tW\le e^{-c_1t/2}W+K$.
-- source:
--   Jin, Pang, Xu, Xu (2022), An approximation to the invariant measure of the limiting diffusion of G/Ph/n+GI queues in the Halfin-Whitt regime and related asymptotics, arXiv:2209.07361v1: the linear bound |f(x)| ≤ C(1+|x|) in (2.2) of Lemma 2.2, p. 9 (via Gurvich 2014, Thm 4.1), together with Lemma A.1, p. 24; Harris' theorem in the form of Hairer–Mattingly (2011), Yet another look at Harris' ergodic theorem, Thm 1.2, applied with the Lyapunov function (1+V)^{1/2}.

import Mathlib
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.EMError

theorem stein_exp_decay {d : ℕ} (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h : EthierKurtz.SDEState d → ℝ,
      (∀ x y, |h x - h y| ≤ ‖x - y‖) →
      ∀ (x : EthierKurtz.SDEState d) (t : ℝ≥0),
        |∫ y, h y ∂(P t x) - ∫ y, h y ∂μ| ≤ C * (1 + ‖x‖) * Real.exp (-c * t) := by sorry

end GPhNGIDiffusion.EMError
