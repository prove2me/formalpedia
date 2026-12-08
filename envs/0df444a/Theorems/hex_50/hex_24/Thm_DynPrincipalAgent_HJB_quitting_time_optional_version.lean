-- Prove2me | Theorems.hex_50.hex_24.Thm_DynPrincipalAgent_HJB_quitting_time_optional_version
-- name    : DynPrincipalAgent.HJB.quitting_time_optional_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:10:40.638204+00:00
-- url     : https://prove2.me/theorems/5024ccd0-a028-5ed9-844a-4dd267eb6859
-- title:
--   The quitting time (3.9) has an optional-time version
-- statement:
--   Assume the standing hypotheses of Assumptions 2.2 and 3.1. Fix $t\le T$, an initial promised value $x$, and an admissible contract $(\eta,Z)\in\mathcal A^\theta_{t,x}$ with Itô integral $J_s=\int_t^s Z_r\,dB_r$. Let $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ be the agent's continuation value (3.4) and
--   $$
--   \tau^{\theta;t,x,\eta,Z}=\inf\{s\ge t:\ \mathcal X_s=\underline L^\theta_s\}\wedge T
--   $$
--   the quitting time (3.9). Then there is a random time $\tau$ such that:
--
--   1. $\tau$ is an $\mathbb F^t$-optional time: $\{\tau<s\}\in\mathcal F^t_s$ for every $s\ge0$;
--   2. $t\le\tau(\omega)\le T$ for every $\omega$;
--   3. $\tau=\tau^{\theta;t,x,\eta,Z}$ almost surely.
--
--   The paper uses the quitting time (3.9) as a stopping time in $\mathcal T_t$, for example in the stopped Itô integrals of (3.10) and in the dynamic programming arguments of Sections 4 and 5. In this formalization the filtration is not completed, and the continuation value has continuous paths only almost surely. The quitting time itself therefore need not be measurable in the required sense. This lemma supplies an optional time that equals it almost surely, which is what the stopping arguments need.
--
--   **Formalization Note.** `M.hitTime θ t x η Z J` is the first time in $[t,T]$ at which the forward process $\mathcal X$ reaches the lower bound $\underline L^\theta$, capped at $T$. The optional version comes from applying the general optional-version lemma for hitting times to the clamped gap process $s\mapsto\mathcal X_{t\vee(s\wedge T)}-\underline L^\theta_{t\vee(s\wedge T)}$. That process is $\mathbb F^t$-adapted and, under Assumption 3.1, almost surely continuous.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 3, (3.4) and (3.9) (the quitting time tau^{theta;t,x,eta,Z} in T_t).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem quitting_time_optional_version {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T)
    {x : ℝ} {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T) ∧ τ =ᵐ[S.P] M.hitTime θ t x η Z J := by sorry
end DynPrincipalAgent.HJB
