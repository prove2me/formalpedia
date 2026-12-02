-- Prove2me | Theorems.hex_6e.hex_ed.Thm_DynPrincipalAgent_HJB_Htil_bounds
-- name    : DynPrincipalAgent.HJB.Htil_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:11:31.702071+00:00
-- url     : https://prove2.me/theorems/6eeda81f-e21a-58b0-bb6d-a470d1b73cdd
-- title:
--   (2.12): $\tilde H\le0\le H$, $|\partial_z\tilde H|\le\Lambda_0|z|$, $|z|^2\le-C\tilde H$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$, and let
--   $$H(\theta;s,z)=z\,I^h(\theta;s,z)-h\big(\theta;s,I^h(\theta;s,z)\big),\qquad \tilde H(\theta;s,z)=-h\big(\theta;s,I^h(\theta;s,z)\big)$$
--   as in (2.11), where $I^h(\theta;s,\cdot)$ is the inverse of $\partial_\alpha h(\theta;s,\cdot)$. Then for every $z\in\mathbb R$:
--
--   1. $\tilde H(\theta;s,z)\le\tilde H(\theta;s,0)=0=H(\theta;s,0)\le H(\theta;s,z)$;
--   2. $\tilde H(\theta;s,\cdot)$ is differentiable and $|\partial_z\tilde H(\theta;s,z)|\le\Lambda_0|z|$;
--   3. $|z|^2\le-C(\Lambda_0)\,\tilde H(\theta;s,z)$ with $C(\Lambda_0)=2\Lambda_0^3$.
--
--   These are the properties of $\tilde H$ listed in (2.12). $\tilde H(\theta;s,Z_s)$ is minus the agent's effort cost under the optimal response to the sensitivity $Z_s$. Item 3 says this cost controls $|Z_s|^2$ from above.
--
--   **Formalization Note** $H$ and $\tilde H$ are `Model.H` and `Model.Htil`. The derivative statement asserts `HasDerivAt` with the value `deriv (M.Htil θ s) z`. The constant $C(\Lambda_0)$ is made explicit.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.11)-(2.12), p. 9. (properties of H̃ from (2.11))

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem Htil_bounds {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    M.Htil θ s z ≤ M.Htil θ s 0 ∧ M.Htil θ s 0 = 0 ∧ M.H θ s 0 = 0 ∧ 0 ≤ M.H θ s z ∧
      HasDerivAt (M.Htil θ s) (deriv (M.Htil θ s) z) z ∧
      |deriv (M.Htil θ s) z| ≤ M.Λ₀ * |z| ∧
      z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * (-M.Htil θ s z) := by sorry
end DynPrincipalAgent.HJB
