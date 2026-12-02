-- Prove2me | Theorems.hex_68.hex_0d.Thm_DynPrincipalAgent_HJB_theorem_7_1_growth
-- name    : DynPrincipalAgent.HJB.theorem_7_1_growth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:11:30.471251+00:00
-- url     : https://prove2.me/theorems/680d7d5e-1193-5a29-b01f-34309aec968c
-- title:
--   Theorem 7.1, (7.5): $-C_0(T-t)\le u^S_0(\theta;t,x)\le C\sqrt{\rho(T-t)-x(T-t)}$
-- statement:
--   Let Assumption 2.2 hold with horizon $T$, payment cap $C_0$ and constant $\Lambda_0$, and let $\rho$ be the modulus of continuity of Assumption 2.2 (iii). Let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the principal's value for committed contracts (7.1). There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, such that for every model, every type $\theta$ for which $s\mapsto I^h(\theta;s,0)$ is Borel measurable, every $0\le t<T$ and every $x\le\overline L^\theta_t$,
--   $$
--   -C_0(T-t)\ \le\ u^S_0(\theta;t,x)\ \le\ C\sqrt{\rho(T-t)-x(T-t)} .
--   $$
--
--   This is the growth condition (7.5) of Theorem 7.1. As the promised utility $x\to-\infty$ the committed value grows at most like $\sqrt{|x|}$, and it vanishes as $t\uparrow T$. Together with the boundary conditions (7.4) it is the growth condition under which the HJB equation (7.6) has a unique viscosity solution.
--
--   **Formalization Note** $u^S_0$ is written inline as `sSup` of the set of rewards of admissible pairs together with a version $I$ of the Itô integral defining $\mathbb P^{\theta,Z}$. The measurability hypothesis makes the zero-sensitivity effort progressively measurable including $s>T$, where `Model.Ih` is unconstrained. With it the value set is nonempty, which the lower bound needs.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (iii), (7.5), p. 35: "Moreover, for x → −∞, u0 satisfies the following growth condition: for ∀t < T, x ≤ L̄^θ_t, −C0(T − t) ≤ u^S_0(θ; t, x) ≤ C √(ρ(T − t) − x(T − t))"; u^S_0 from (7.1), p. 34.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_growth (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ),
      (Measurable fun s : ℝ => M.Ih θ s 0) →
    ∀ (t : ℝ≥0) (x : ℝ), t < M.T → x ≤ M.Lbar θ t →
      -M.C₀ * ((M.T : ℝ) - t) ≤
        sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
          IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
          v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} ∧
      sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
          IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
          v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}
        ≤ C * Real.sqrt (M.ρ ((M.T : ℝ) - t) - x * ((M.T : ℝ) - t)) := by sorry
end DynPrincipalAgent.HJB
