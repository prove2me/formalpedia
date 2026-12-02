-- Prove2me | Theorems.hex_d8.hex_06.Thm_DynPrincipalAgent_HJB_Ih_deriv_bounds
-- name    : DynPrincipalAgent.HJB.Ih_deriv_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:11:31.725166+00:00
-- url     : https://prove2.me/theorems/d806b5b3-ad6d-5d0a-9af4-8c72946e0779
-- title:
--   (2.12): $0<1/\Lambda_0\le\partial_zI^h\le\Lambda_0$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$, and let $I^h(\theta;s,\cdot)$ be the inverse function of $\partial_\alpha h(\theta;s,\cdot)$ from (2.10). Then $I^h(\theta;s,\cdot)$ is differentiable on $\mathbb R$, and for every $z\in\mathbb R$
--   $$0<\frac1{\Lambda_0}\le\partial_zI^h(\theta;s,z)\le\Lambda_0<\infty .$$
--
--   This is the derivative form of the bound on $\partial_zI^h$ in (2.12). It says that the agent's optimal effort $I^h(\theta;s,z)$ responds to the sensitivity $z$ of the contract at a rate bounded above and below. It follows from the inverse function theorem, since $\frac1{\Lambda_0}\le\partial^2_{\alpha\alpha}h\le\Lambda_0$ by Assumption 2.2.
--
--   **Formalization Note** $I^h$ is `Model.Ih`, defined by `Function.invFun` of `deriv (M.h θ s)`. The statement asserts `HasDerivAt` with the value `deriv (M.Ih θ s) z`, which gives differentiability.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.11)-(2.12), p. 9. ("0 < 1/Λ0 ≤ ∂zIh(θ; s, z) ≤ Λ0 < ∞")

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem Ih_deriv_bounds {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    HasDerivAt (M.Ih θ s) (deriv (M.Ih θ s) z) z ∧
      1 / M.Λ₀ ≤ deriv (M.Ih θ s) z ∧ deriv (M.Ih θ s) z ≤ M.Λ₀ := by sorry
end DynPrincipalAgent.HJB
