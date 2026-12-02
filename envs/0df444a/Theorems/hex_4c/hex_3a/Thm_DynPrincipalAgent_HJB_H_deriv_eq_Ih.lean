-- Prove2me | Theorems.hex_4c.hex_3a.Thm_DynPrincipalAgent_HJB_H_deriv_eq_Ih
-- name    : DynPrincipalAgent.HJB.H_deriv_eq_Ih
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:55:13.665158+00:00
-- url     : https://prove2.me/theorems/4c3a40bb-da0c-53b2-9b8c-12efe9fbcbbb
-- title:
--   (2.12): $\partial_zH=I^h$ and $|\partial_zH|\le\Lambda_0|z|$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$. Let $I^h(\theta;s,\cdot)$ be the inverse of $\partial_\alpha h(\theta;s,\cdot)$, and
--   $$H(\theta;s,z)=z\,I^h(\theta;s,z)-h\big(\theta;s,I^h(\theta;s,z)\big)=\sup_{\alpha}\big[\alpha z-h(\theta;s,\alpha)\big].$$
--   Then $H(\theta;s,\cdot)$ is differentiable, with
--   $$\partial_zH(\theta;s,z)=I^h(\theta;s,z),\qquad\text{and hence}\qquad|\partial_zH(\theta;s,z)|\le\Lambda_0|z| .$$
--
--   This is the envelope property of the agent's Hamiltonian: since $I^h$ is the maximizing effort, the derivative of the optimal value in $z$ is the optimal effort. The bound is the estimate $|\partial_zH|\le\Lambda_0|z|$ of (2.12). Together with $H(\theta;s,0)=0$ it gives the quadratic growth of $H$, and it makes $z\mapsto H(\theta;s,z)$ locally Lipschitz, as needed for the BSDE (2.13).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.11)-(2.12), p. 9 ("Ih is the maximum argument of H" and |∂zH| ≤ Λ0|z|).

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem H_deriv_eq_Ih {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    HasDerivAt (M.H θ s) (M.Ih θ s z) z ∧ |deriv (M.H θ s) z| ≤ M.Λ₀ * |z| := by sorry
end DynPrincipalAgent.HJB
