-- Prove2me | Theorems.hex_87.hex_ea.Thm_DynPrincipalAgent_HJB_eq_4_12
-- name    : DynPrincipalAgent.HJB.eq_4_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:16:18.532099+00:00
-- url     : https://prove2.me/theorems/87eab3f5-c93a-56ee-8860-4c4338301ba7
-- title:
--   (4.12): $\mathcal X^{n}_s-\mathcal X^{\delta}_s=n(s-t)-\delta$
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$, a starting time $t$, a level $x$, numbers $\delta$ and $n\ge0$, and processes $(\eta,Z,J)$, where $J$ plays the role of $\int Z\,dB$. Consider one path $\omega$ along which $\eta_r\le C_0$ for $r\in[t,T]$. Lower the payment on the short interval $[t,t+\delta/n)$ by
--   $$\eta^n_r:=I^f\big(\theta;r,f(\theta;r,\eta_r)-n\big)\ \text{ for } r<t+\tfrac\delta n,\qquad \eta^n_r:=\eta_r\ \text{ otherwise},$$
--   so that $f(\theta;r,\eta^n_r)=f(\theta;r,\eta_r)-n$ there. Then:
--
--   1. $\eta^n_r\le\eta_r$ for every $r\in[t,T]$.
--   2. For every $s\in[t,t+\delta/n]$ with $s\le T$ at which the drift $f(\theta;\cdot,\eta)+H(\theta;\cdot,Z)$ is integrable on $[t,s]$, the forward processes (2.14) started from $x$ and from $x+\delta$ satisfy
--   $$\mathcal X^{\theta;t,x,\eta^n,Z}_s-\mathcal X^{\theta;t,x+\delta,\eta,Z}_s=n\,(s-t)-\delta .$$
--
--   This is (4.12) in the proof of Proposition 4.1, for $t=0$ and $t_n=\delta/n$. The difference is negative on $[t,t+t_n)$ and vanishes at $t+t_n$, so the contract started from the lower level $x$ catches up with the original one exactly at $t+t_n$ and coincides with it afterwards. This is the construction behind the monotonicity of $u_1(\theta;t,\cdot)$.
--
--   **Formalization Note** The statement is pathwise: `Model.fwd` is the forward process (2.14) along a fixed $\omega$, with $\int_t^s Z\,dB=J_s-J_t$. The modified payment is the `let`-bound process `ηn`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.1, (4.11)-(4.12), p. 20 ("f(θ; s, η^n_s) = f(θ; s, η_s) − n, then X^n_s − X^{θ;0,xδ,η,Z}_s = ns − δ < 0 for s ∈ [0, tn); and X^n_{tn} − X^{θ;0,xδ,η,Z}_{tn} = 0"); also "the fact η^n ≤ η", p. 20.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_12 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (θ : Θ) {Ω : Type} (t : ℝ≥0) (x δ n : ℝ) (hn : 0 ≤ n)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → η r ω ≤ M.C₀) :
    let ηn : ℝ≥0 → Ω → ℝ := fun r ω' =>
      if (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω') - n) else η r ω'
    (∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ηn r ω ≤ η r ω) ∧
    ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ / n → s ≤ M.T →
      IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s) →
      M.fwd θ t x ηn Z J s ω - M.fwd θ t (x + δ) η Z J s ω = n * ((s : ℝ) - t) - δ := by sorry
end DynPrincipalAgent.HJB
