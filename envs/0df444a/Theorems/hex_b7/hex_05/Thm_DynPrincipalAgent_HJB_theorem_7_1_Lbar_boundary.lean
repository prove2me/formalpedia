-- Prove2me | Theorems.hex_b7.hex_05.Thm_DynPrincipalAgent_HJB_theorem_7_1_Lbar_boundary
-- name    : DynPrincipalAgent.HJB.theorem_7_1_Lbar_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:23:54.978607+00:00
-- url     : https://prove2.me/theorems/b70515b5-358d-5ade-a5ab-5ec6f0f3c5b1
-- title:
--   Theorem 7.1 (7.4): $u^S_0(\theta;t,\overline L^\theta_t)=-C_0(T-t)$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the principal's value for committed contracts (7.1). Then for every $0\le t<T$,
--   $$
--   u^S_0\big(\theta;t,\overline L^\theta_t\big)=-C_0\,(T-t),
--   $$
--   which is the upper-barrier boundary condition in (7.4) of Theorem 7.1 (iii).
--
--   At the upper barrier the only admissible way to deliver the agent's promised utility is the maximal payment $\eta\equiv C_0$ with zero sensitivity, so every admissible reward equals $-C_0(T-t)$ (`theorem_7_1_Lbar_value`). The set of rewards is nonempty (`theorem_7_1_growth_lower`), hence it is the singleton $\{-C_0(T-t)\}$.
--
--   **Formalization Note** The value $u^S_0$ is written out as the supremum (`sSup`) of the set of rewards of admissible pairs $(\eta,Z)\in\mathcal A^\theta_{t,x}$ (`InA`), each paired with a version $I$ of the Itô integral defining $\mathbb P^{\theta,Z}$ (`girsanov`). The measurability hypothesis is used only for nonemptiness. It makes the zero-sensitivity effort progressively measurable on the whole time axis, including $s>T$ where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (iii), boundary condition (7.4), p. 34: "u^S_0(θ; t, L̄^θ_t) = −C0(T − t), ∀t ∈ [0, T)", with u^S_0 from (7.1), p. 34.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_Lbar_boundary {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.Lbar θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} = -M.C₀ * ((M.T : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
