-- Prove2me | Theorems.hex_55.hex_ad.Thm_PolyakJuditsky_Averaging_error_power_summable
-- name    : PolyakJuditsky.Averaging.error_power_summable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:15.0364+00:00
-- url     : https://prove2.me/theorems/55ad9f83-3df4-57c6-8533-ecc4ac86b2b7
-- title:
--   $\sum_t|\Delta_t|^{1+\lambda}t^{-1/2}<\infty$ almost surely
-- statement:
--   Assume the hypotheses of Theorem 2 (p. 841) in the corrected form of the mission definitions: $R:\mathbb R^N\to\mathbb R^N$ is continuous, $V$ is a Lyapunov function as in Assumption 3.1, $R$ is linearizable at $x^*$ with matrix $G$ and exponent $\lambda$ (Assumption 3.2), the noise $\xi_t=\xi_t(0)+\zeta_t$ satisfies Assumption 3.3 and the steps $\gamma_t$ satisfy Assumption 3.4. Let $x_t$ be the iterate of algorithm (7), $x_t=x_{t-1}-\gamma_t(R(x_{t-1})+\xi_t)$, $x_0$ nonrandom, and $\Delta_t=x_t-x^*$.
--
--   Then almost surely
--
--   $$\sum_{t\ge0}|\Delta_t|^{1+\lambda}\,(t+1)^{-1/2}<\infty .$$
--
--   This is the summability estimate of Part 3 of the proof of Theorem 2 (pp. 850-851), obtained through stopping times from the bound $E(|\Delta_t|^2\chi_t)=O(\gamma_t)$ on the event that the error stays in the region where Assumption 3.1's local drift inequality holds, and from Eq. (10). It is what makes the linearisation error vanish at the $\sqrt t$ scale in Part 4.
-- source:
--   B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 2, Part 3, pp. 850-851, Eq. (10)

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem error_power_summable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    ∀ᵐ ω ∂P, Summable (fun t : ℕ => ‖saIterate x₀ γ R ξ t ω - xstar‖ ^ (1 + lam) *
      ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by sorry

end PolyakJuditsky.Averaging
