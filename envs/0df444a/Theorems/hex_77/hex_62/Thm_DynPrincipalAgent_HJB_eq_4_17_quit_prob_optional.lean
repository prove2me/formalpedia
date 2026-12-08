-- Prove2me | Theorems.hex_77.hex_62.Thm_DynPrincipalAgent_HJB_eq_4_17_quit_prob_optional
-- name    : DynPrincipalAgent.HJB.eq_4_17_quit_prob_optional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:03:08.644846+00:00
-- url     : https://prove2.me/theorems/7762e580-df8e-57e5-8e68-c48cfb590757
-- title:
--   (4.17): $\mathbb P^{\theta,Z}(\tau<T)\le\Lambda_0(\overline L^\theta_t-x)$, no stopping-time assumption
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, a time $t<T$, an initial state $x$, and a contract $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ the continuous version of $\int Z\mathbf 1_{[t,T]}\,dB$. Let
--
--   $$
--   \tau=\inf\{s\ge t:X^{\theta;t,x,\eta,Z}_s=\underline L^\theta_s\}\wedge T
--   $$
--
--   be the agent's quitting time. Let $\mathbb P^{\theta,Z}$ be the Girsanov measure of the agent's optimal effort $I^h(\theta;\cdot,Z)$, computed from an almost surely continuous version $I$ of $\int I^h(\theta;s,Z_s)\mathbf 1_{[t,T]}(s)\,dB_s$. Then
--
--   $$
--   \mathbb P^{\theta,Z}\big(\tau<T\big)\le\Lambda_0\big(\overline L^\theta_t-x\big).
--   $$
--
--   This is the quitting-probability estimate (4.17) in the proof of the continuity estimate (4.2) of Proposition 4.2 (i). An agent who starts within $\delta$ of the upper barrier $\overline L^\theta$ quits before the end of the contract with probability at most $\Lambda_0\delta$.
--
--   **Formalization Note.** The quitting time is the platform's `hitTime`. It is the hitting time of an almost surely continuous process and need not be a stopping time of the (non-completed) filtration. Unlike the earlier `eq_4_17_quit_prob_upper`, no stopping-time hypothesis is made. The continuous version $I$ only fixes a version of the density; $\mathbb P^{\theta,Z}$ depends on $I$ only through $I_T-I_t$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.2, proof of Proposition 4.2 (i), (4.17), p. 22: P^{θ,Z}(τ < T) ≤ Λ_0 δ when the distance to the upper barrier is δ.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_quit_prob_optional {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
    (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t : ℝ≥0) (htT : t < M.T) (x : ℝ)
    (η Z J I : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T)) :
    M.girsanov S t (M.alpha (fun _ _ => θ) Z) I {ω | M.hitTime θ t x η Z J ω < M.T}
      ≤ ENNReal.ofReal (M.Λ₀ * (M.Lbar θ t - x)) := by sorry
end DynPrincipalAgent.HJB
