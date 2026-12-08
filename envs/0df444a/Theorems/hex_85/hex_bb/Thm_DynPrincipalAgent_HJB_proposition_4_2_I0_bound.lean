-- Prove2me | Theorems.hex_85.hex_bb.Thm_DynPrincipalAgent_HJB_proposition_4_2_I0_bound
-- name    : DynPrincipalAgent.HJB.proposition_4_2_I0_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:27:48.179409+00:00
-- url     : https://prove2.me/theorems/85bb2d9c-e576-51c6-a448-2c6725aac55a
-- title:
--   Proposition 4.2 (ii): $|I_0|\le\Lambda_0T\rho(\delta)$
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$, a time $t\ge0$ and a shift $\delta\ge0$. Let $Q$ be any probability measure, $Z$ any process, and $\tau$ any random time with $t\le\tau\le T-\delta$. Then
--   $$
--   \Big|\mathbb E^Q\Big[\int_t^\tau\big(I^h(\theta;s,Z_s)-I^h(\theta;s+\delta,Z_s)\big)\,ds\Big]\Big|\le\Lambda_0\,T\,\rho(\delta).
--   $$
--
--   With $Q=\mathbb P^{\theta,Z}$ and $t=0$ this is the estimate $|I_0|\le C\rho(\delta)$ for the first term of the decomposition (4.28) in the proof of Proposition 4.2 (ii). The time-shifted contract changes the agent's effort by at most $\Lambda_0\rho(\delta)$ per unit of time.
--
--   **Formalization Note** The bound is uniform and pathwise, so no measurability or integrability of the integrand is assumed. When the inner integral is not integrable, the Bochner integral is $0$ and the bound holds trivially.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 3, (4.28), p. 26: "I0 := E^{θ,Z}[∫_0^τ [Ih(θ; s, Z_s) − Ih(θ; s + δ, Z_s)] ds] ... First, by the regularity of h we have |I0| ≤ Cρ(δ)"; I^h from (2.10), Assumption 2.2 (ii)-(iii), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_I0_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (t : ℝ) (ht : 0 ≤ t) (δ : ℝ) (hδ : 0 ≤ δ) (Z : ℝ → Ω → ℝ)
    (τ : Ω → ℝ) (hτ : ∀ ω, t ≤ τ ω ∧ τ ω + δ ≤ M.T) :
    |∫ ω, (∫ s in Icc t (τ ω), (M.Ih θ s (Z s ω) - M.Ih θ (s + δ) (Z s ω))) ∂Q|
      ≤ M.Λ₀ * M.T * M.ρ δ := by sorry
end DynPrincipalAgent.HJB
