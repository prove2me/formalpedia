-- Prove2me | Theorems.hex_d0.hex_dc.Thm_DynPrincipalAgent_HJB_eq_4_17_I1_bound_optional
-- name    : DynPrincipalAgent.HJB.eq_4_17_I1_bound_optional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:05:50.196846+00:00
-- url     : https://prove2.me/theorems/d0dc0c81-a45e-5970-88cc-d3aa84aa712d
-- title:
--   (4.17): the bound $I_1\le C(\sqrt\delta+\delta)$, no stopping-time assumption
-- statement:
--   For every horizon $T$ and constants $C_0,\Lambda_0,K$ there is a constant $C>0$ with the following property. Let Assumptions 2.2 and 3.1 hold for a model with these $T,C_0,\Lambda_0$; fix a type $\theta$, a time $t<T$, and an initial state $x\le\overline L^\theta_t$. Let $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with quitting time $\tau$. Let $I$ be an almost surely continuous version of $\int I^h(\theta;s,Z_s)\mathbf 1_{[t,T]}(s)\,dB_s$, which defines $\mathbb P^{\theta,Z}$. Let $g$ be any function with $|g|\le K$. Then, with $\delta=\overline L^\theta_t-x$,
--
--   $$
--   \mathbb E^{\theta,Z}\Big[\Big(\int_t^\tau\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+g(\tau)\mathbf 1_{\{\tau<T\}}+C_0(T-t)\Big)^+\Big]\le C\big(\sqrt\delta+\delta\big).
--   $$
--
--   This is the bound $I_1\le C\sqrt\delta+\Lambda_0\delta$ of (4.17) in the proof of Proposition 4.2 (i), with $g=\underline u_0$. It controls the loss from an agent started within $\delta$ of the upper barrier.
--
--   **Formalization Note.** The quitting time is the platform's `hitTime`, and no stopping-time property of it is assumed. Unlike the earlier `eq_4_17_I1_bound`, the stopping-time hypothesis is replaced by the existence of a continuous version $I$; this hypothesis only fixes a version of the Girsanov density.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.2, proof of Proposition 4.2 (i), estimate of I_1 culminating in (4.17), p. 22 (uses (2.20) of Lemma 2.5 and the quitting probability bound).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_I1_bound_optional : ∀ (T : ℝ≥0) (C₀ Λ₀ K : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ →
    M.A22 → M.A31 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J →
      IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
      (∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T)) →
      ∀ g : ℝ → ℝ, (∀ s, |g s| ≤ K) →
      ∫⁻ ω, ENNReal.ofReal ((∫ r in Icc (t : ℝ) (M.hitTime θ t x η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)) +
          (if M.hitTime θ t x η Z J ω < M.T then g (M.hitTime θ t x η Z J ω) else 0) +
          M.C₀ * ((M.T : ℝ) - t)) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
        ≤ ENNReal.ofReal (C * (Real.sqrt (M.Lbar θ t - x) + (M.Lbar θ t - x))) := by sorry
end DynPrincipalAgent.HJB
