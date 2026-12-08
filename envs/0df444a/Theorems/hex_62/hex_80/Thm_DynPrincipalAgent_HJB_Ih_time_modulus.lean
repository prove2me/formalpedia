-- Prove2me | Theorems.hex_62.hex_80.Thm_DynPrincipalAgent_HJB_Ih_time_modulus
-- name    : DynPrincipalAgent.HJB.Ih_time_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:27:49.421147+00:00
-- url     : https://prove2.me/theorems/628073a9-2b78-5919-9a19-1c566a9de983
-- title:
--   $|I^h(\theta;s,z)-I^h(\theta;s',z)|\le\Lambda_0\rho(|s-s'|)$
-- statement:
--   Let Assumption 2.2 hold. For a type $\theta$, times $s,s'\in[0,T]$ and every $z\in\mathbb R$,
--   $$
--   \big|I^h(\theta;s,z)-I^h(\theta;s',z)\big|\le\Lambda_0\,\rho\big(|s-s'|\big),
--   $$
--   where $I^h(\theta;s,\cdot)$ is the inverse of $\partial_\alpha h(\theta;s,\cdot)$ (2.10), the agent's optimal effort for sensitivity $z$.
--
--   The optimal effort is uniformly continuous in time. This follows from the time-regularity of $\partial_\alpha h$ (Assumption 2.2 (iii)) and the strong convexity $\partial_{\alpha\alpha}h\ge1/\Lambda_0$ (Assumption 2.2 (ii)). It is the "regularity of $h$" invoked for $|I_0|\le C\rho(\delta)$ in the proof of Proposition 4.2 (ii).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 3, (4.28), p. 26: "I0 := E^{θ,Z}[∫_0^τ [Ih(θ; s, Z_s) − Ih(θ; s + δ, Z_s)] ds] ... First, by the regularity of h we have |I0| ≤ Cρ(δ)"; I^h from (2.10), Assumption 2.2 (ii)-(iii), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem Ih_time_modulus {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (hs' : s' ∈ Icc (0:ℝ) M.T)
    (z : ℝ) : |M.Ih θ s z - M.Ih θ s' z| ≤ M.Λ₀ * M.ρ |s - s'| := by sorry
end DynPrincipalAgent.HJB
