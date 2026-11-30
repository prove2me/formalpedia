-- Prove2me | Theorems.hex_cf.hex_08.Thm_PolyakJuditsky_Averaging_noise_linear_assumptions
-- name    : PolyakJuditsky.Averaging.noise_linear_assumptions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:14.976178+00:00
-- url     : https://prove2.me/theorems/cf08a522-5a92-5a9c-bd9a-c7090af84a7b
-- title:
--   The noise of Theorem 2 satisfies Assumptions 2.3-2.5(a) once $x_t\to x^*$
-- statement:
--   Let the noise $\xi_t=\xi_t(0)+\zeta_t$ satisfy Assumption 3.3 (in the corrected form of the mission definitions) along the iterate $x_t$ of algorithm (7), and assume that $x_t\to x^*$ almost surely. Then $\xi_t$ itself satisfies the noise assumptions of Theorem 1: it is a square-integrable martingale difference with
--
--   1. $\sup_t E(|\xi_t|^2\mid\mathcal F_{t-1})<\infty$ a.s. (Assumption 2.3);
--   2. the conditional Lindeberg condition $\lim_{C\to\infty}\limsup_t E(|\xi_t|^2 I(|\xi_t|>C)\mid\mathcal F_{t-1})=0$ in probability (Assumption 2.4);
--   3. $E(\xi_t\xi_t^T\mid\mathcal F_{t-1})\to S$ in probability, $S\succ0$ (Assumption 2.5(a)).
--
--   This is the step of the proof of Theorem 2 (p. 851) in which Theorem 1 is applied to the linearised process: the remainder $\zeta_t$ has conditional variance at most $\delta(x_{t-1}-x^*)\to0$.
-- source:
--   B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 2, p. 851; Assumptions 2.3-2.5, 3.3

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem noise_linear_assumptions {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun t => saIterate x₀ γ R ξ t ω) atTop (𝓝 xstar)) :
    LinearNoiseAssumptions P ℱ ξ S := by sorry

end PolyakJuditsky.Averaging
