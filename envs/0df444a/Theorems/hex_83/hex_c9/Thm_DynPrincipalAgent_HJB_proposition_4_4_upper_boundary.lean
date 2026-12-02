-- Prove2me | Theorems.hex_83.hex_c9.Thm_DynPrincipalAgent_HJB_proposition_4_4_upper_boundary
-- name    : DynPrincipalAgent.HJB.proposition_4_4_upper_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:20:38.757031+00:00
-- url     : https://prove2.me/theorems/83c9d882-50cc-5789-b80e-eba3e0a6f9b4
-- title:
--   Proposition 4.4: $u_1(\theta;t,\overline L^\theta_t)=-C_0(T-t)$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), fix a type $\theta$, and let $\overline L^\theta_t=\int_t^T f(\theta;s,C_0)\,ds$ be the upper barrier (2.17). Assume moreover that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $t\in[0,T)$,
--   $$u_1\big(\theta;t,\overline L^\theta_t\big)=-C_0\,(T-t),$$
--   and likewise $u_n(\theta;t,\overline L^\theta_t)=-C_0(T-t)$ for every $n$.
--
--   This is the first boundary condition in (4.4) of Proposition 4.4, and the corresponding boundary condition for $u_n$ in Theorem 5.1. At the upper barrier the only admissible contract pays the maximal wage $\eta\equiv C_0$ with $Z\equiv0$. The agent then exerts no effort and never quits, so the principal receives $-C_0$ per unit of time.
--
--   **Formalization Note** $u_1$ is `Model.u1` and $u_n$ is `Model.uN`; both are suprema of `valSetWith` with new-hire values $\bar u_0$ and $\bar u_{n-1}$. The admissibility of a contract asks the Itô integral of the effort $\alpha_s=I^h(\theta;s,Z_s)\mathbf 1_{[t,\infty)}(s)$ to exist, which needs $\alpha$ to be progressively measurable on the whole time axis, including $s>T$. There `Model.Ih` is an unconstrained choice of inverse. The measurability hypothesis on $s\mapsto I^h(\theta;s,0)$ supplies exactly this: it holds, for instance, whenever $h$ satisfies the standing assumptions on all of $[0,\infty)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.4, (4.4), p. 18 ("u1(θ; t, L̄θ_t) = −C0(T − t), ∀t ∈ [0, T)"); Theorem 5.1 (iv), (5.4) ("un(θ; t, L̄θ_t) = −C0(T − t), ∀t ∈ [0, T)").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_4_upper_boundary {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) :
    M.u1 S θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) ∧
      ∀ n : ℕ, M.uN S n θ t (M.Lbar θ t) = -M.C₀ * ((M.T : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
