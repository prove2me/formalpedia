-- Prove2me | Theorems.hex_87.hex_34.Thm_DynPrincipalAgent_HJB_lemma_4_7_upper_prob
-- name    : DynPrincipalAgent.HJB.lemma_4_7_upper_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:48:11.335702+00:00
-- url     : https://prove2.me/theorems/87347c11-5659-5aa6-8a52-bba448a2e010
-- title:
--   Lemma 4.7: $\mathbb P^{\theta,1}(\sup_{[t,t+\delta]}(B^{\theta,1}_s-B^{\theta,1}_t)\ge a)\le C\sqrt\delta/(a-\Lambda_0\delta)$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, times $t\ge0$ and $\delta>0$ with $t+\delta\le T$, and let $\mathbb P^{\theta,1}$ be the Girsanov measure of the bounded effort $I^h(\theta;\cdot,1)$. Under $\mathbb P^{\theta,1}$ the process
--   $$
--   B^{\theta,1}_s=B_s-\int_t^sI^h(\theta;r,1)\,dr
--   $$
--   plays the role of a Brownian motion. For every $a>\Lambda_0\delta$,
--   $$
--   \mathbb P^{\theta,1}\Big(\exists s\in[t,t+\delta]:\ B^{\theta,1}_s-B^{\theta,1}_t\ge a\Big)\le\frac{e^{\Lambda_0^2T/2}\sqrt{2\delta}}{a-\Lambda_0\delta}.
--   $$
--
--   Combined with `lemma_4_7_upper_inclusion` ($a=1/\Lambda_0-(1+\Lambda_1+2\Lambda_0)\delta$), this shows that the contract $(C_0,1)$ in the proof of Lemma 4.7, started within $\delta$ of the lower barrier, reaches the upper barrier $\overline L^\theta$ before time $t+\delta$ with probability $O(\sqrt\delta)$. This is what is needed to repair the admissibility of the contract (4.13), which must also be stopped at $\overline L^\theta$, without changing the estimate (4.14).
--
--   **Formalization Note** The proof does not use a Girsanov theorem. It bounds the $\mathbb P$-probability of the corresponding event for $B$ by the reflection principle, and transfers it to $\mathbb P^{\theta,1}$ by the Cauchy–Schwarz inequality with $\mathbb E^{\mathbb P}[(d\mathbb P^{\theta,1}/d\mathbb P)^2]\le e^{\Lambda_0^2T}$. The event is not assumed measurable.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (4.13)-(4.14) p. 21 and proof pp. 42-43 (probability estimates under P^{θ,1}); upper-barrier counterpart of "P^{θ,1}(inf_{t≤s≤t+δ}[B^{θ,1}_s − B^{θ,1}_t] > −Cδ) ≤ C√δ".

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_upper_prob {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t δ : ℝ≥0) (hδ : 0 < δ) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (a : ℝ) (ha : M.Λ₀ * δ < a) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
          (a - M.Λ₀ * δ)) := by sorry
end DynPrincipalAgent.HJB
