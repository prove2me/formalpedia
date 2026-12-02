-- Prove2me | Theorems.hex_be.hex_60.Thm_DynPrincipalAgent_HJB_proposition_6_1_stopping
-- name    : DynPrincipalAgent.HJB.proposition_6_1_stopping
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:25.505724+00:00
-- url     : https://prove2.me/theorems/be60e5c7-d3e3-538f-acc9-9ac1bfdefde1
-- title:
--   Proposition 6.1 (i): finitely many quittings (stopping-time quitting sequence)
-- statement:
--   Let Assumptions 2.2 and 3.1 hold. There is a constant $C>0$ depending only on $T$, $C_0$, $\Lambda_0$, $\Lambda_1$ with the following property. Let $\theta$ be a type, $(t,x)\in D_\theta$, and $(\eta,Z,\zeta)\in\mathcal A^{\infty,\theta}_{t,x}$ with quitting times $\{\tau_i\}$ as in (5.8), each of which is an $\mathbb F^t$-stopping time. Then
--   $$\mathbb P^{\zeta,Z}(\tau_n<T)\le\frac Cn\quad\text{for all }n\ge1,\qquad\text{and consequently}\qquad\mathbb P^{\zeta,Z}\big(\tau_n<T\ \text{for all }n\big)=0.$$
--
--   This is Proposition 6.1 (i) with the stopping-time property of the quitting times made explicit; the source's proof uses it when it conditions on $\mathcal F_{\tau_i}$. Without it the formal `proposition_6_1` quantifies over models in which $\theta\mapsto R^\theta_s,c^\theta_s$ need not be measurable, so that $\tau_2,\tau_3,\dots$ need not be measurable.
--
--   Because each agent's quitting cost is at least $1/\Lambda_0$ and the barriers are Lipschitz, every agent stays for a while. The principal therefore sees only finitely many quittings, and the constraint $\lim_i\tau_i=T$ in (6.1) is redundant.
--
--   **Formalization Note** The stopping-time hypothesis reads $\{\tau_i\le s\}\in\mathcal F^t_s$ for all $i$ and $s$. $C$ is chosen before the model and is uniform over types, starting points, controls and $n$. $\mathbb P^{\zeta,Z}$ is the Girsanov measure built from the Itô integral of $I^h(\zeta;\cdot,Z)$.
-- source:
--   Zhang & Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 6.1 (i), (6.3), p. 31; proof in Appendix p. 45 (which conditions on F_{τ_i}).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_6_1_stopping : ∀ (T : ℝ≥0) (C₀ Λ₀ Λ₁ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ),
      M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.Λ₁ = Λ₁ → M.Standing →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      ((t : ℝ), x) ∈ M.D θ →
      ∀ (η Z : ℝ≥0 → Ω → ℝ) (ζ : ℝ≥0 → Ω → Θ) (J : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
        (X : ℝ≥0 → Ω → ℝ), M.InAinf S θ t x η Z ζ J τ X →
      (∀ (i : ℕ) (s : ℝ≥0), MeasurableSet[S.filt t s] {ω | τ i ω ≤ s}) →
      ∀ I : ℝ≥0 → Ω → ℝ, IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha ζ Z)) I →
        (∀ n : ℕ, 1 ≤ n →
          M.girsanov S t (M.alpha ζ Z) I {ω | τ n ω < M.T} ≤ ENNReal.ofReal (C / n)) ∧
        M.girsanov S t (M.alpha ζ Z) I {ω | ∀ n : ℕ, 1 ≤ n → τ n ω < M.T} = 0 := by sorry
end DynPrincipalAgent.HJB
