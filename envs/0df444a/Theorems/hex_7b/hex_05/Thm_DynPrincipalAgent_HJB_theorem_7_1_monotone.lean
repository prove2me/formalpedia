-- Prove2me | Theorems.hex_7b.hex_05.Thm_DynPrincipalAgent_HJB_theorem_7_1_monotone
-- name    : DynPrincipalAgent.HJB.theorem_7_1_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:37:28.400134+00:00
-- url     : https://prove2.me/theorems/7b0510fc-d453-5c54-a587-9eb53ea83fd4
-- title:
--   Theorem 7.1 (i): $u^S_0(\theta;t,\cdot)$ is decreasing on $(-\infty,\overline L^\theta_t]$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the principal's value for committed contracts (7.1). Then for $0\le t<T$ and $x\le x'\le\overline L^\theta_t$,
--   $$
--   u^S_0(\theta;t,x')\ \le\ u^S_0(\theta;t,x),
--   $$
--   that is, $u^S_0(\theta;t,\cdot)$ is decreasing on $(-\infty,\overline L^\theta_t]$. This is Theorem 7.1 (i). Consequently, the committed value $V^{S,P}_0(\theta;t)$ is $u^S_0(\theta;t,R^\theta_t)$.
--
--   A higher promised utility can only cost the principal more. Any contract delivering $x'=x+\delta$ is turned into one delivering $x$ by paying less on a short initial window: the shifted contract (4.11) with the same sensitivity $Z$. Same $Z$ means same effort and same $\mathbb P^{\theta,Z}$, and the principal's reward increases pathwise.
--
--   **Formalization Note** The value is written as `sSup` of the set of rewards of admissible pairs together with a version $I$ of the Itô integral. The measurability hypothesis guarantees that the value set at $x'$ is nonempty; it makes the zero-sensitivity effort progressively measurable including $s>T$, where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (i), p. 34: "For each θ ∈ Θ and t < T, u^S_0(θ; t, ·) is decreasing in x ∈ (−∞, L̄^θ_t]", with u^S_0 from (7.1); proof as in Proposition 4.1, pp. 19-21 (construction (4.11)-(4.12)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_monotone {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) (x x' : ℝ)
    (hxx' : x ≤ x') (hx' : x' ≤ M.Lbar θ t) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x' η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by sorry
end DynPrincipalAgent.HJB
