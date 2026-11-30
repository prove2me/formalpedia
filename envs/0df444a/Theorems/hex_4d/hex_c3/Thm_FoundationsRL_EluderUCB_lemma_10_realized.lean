-- Prove2me | Theorems.hex_4d.hex_c3.Thm_FoundationsRL_EluderUCB_lemma_10_realized
-- name    : FoundationsRL.EluderUCB.lemma_10_realized
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:47.022568+00:00
-- url     : https://prove2.me/theorems/4dc34765-d3ec-41aa-9c1a-52e1ec0506ba
-- title:
--   Lemma 10 for generalized UCB, with realized squared errors
-- statement:
--   Let $\mathcal F$ be a finite class of measurable functions $\Pi\to[0,1]$ containing the mean reward $f^\star$, let rewards lie in $[0,1]$, and let $\pi^1,\dots,\pi^T$ be chosen by an arbitrary, possibly randomized, algorithm in the structured bandit protocol. Let $\hat f^t$ be an empirical square-loss minimizer over the first $t-1$ rounds (almost surely, for every $t\in[T]$), set $\beta=8\log(|\mathcal F|/\delta)$ with $\delta>0$, and let
--   $$\mathcal F^t=\Bigl\{f\in\mathcal F:\ \sum_{i=1}^{t-1}(f(\pi^i)-r^i)^2\le\sum_{i=1}^{t-1}(\hat f^t(\pi^i)-r^i)^2+\beta\Bigr\}.$$
--   Then with probability at least $1-\delta$, simultaneously:
--
--   1. $f^\star\in\mathcal F^t$ for all $t\in[T]$;
--   2. for all $\tau\in[T]$ and all $f\in\mathcal F^\tau$,
--   $$\sum_{t=1}^{\tau-1}\bigl(f(\pi^t)-f^\star(\pi^t)\bigr)^2\le4\beta.$$
--
--   This is the form of Lemma 10 used in the proof of Proposition 12 on p. 60: item 2 says $\mathcal F^t\subseteq\bar{\mathcal F}^t=\{f\in\mathcal F:\sum_{i<t}(f(\pi^i)-f^\star(\pi^i))^2\le4\beta\}$, with the realized squared errors on the decisions actually played (for the deterministic UCB rule these coincide with the conditional expectations of the source).
--
--   **Formalization Note.** The failure probability is bounded as an outer measure, $P\{\omega:\neg\,\mathrm{good}(\omega)\}\le\delta$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, Lemma 10, p. 41, in the notation of §4.1.1, p. 58, as used in the proof of Proposition 12, p. 60 (items 1 and 2: f* in F^t and F^t contained in the set of functions with past squared error at most 4β).

import Mathlib
import Definitions.hex_ca.hex_f4.Def_FoundationsRL_EluderUCB_meanReward
import Definitions.hex_6d.hex_1f.Def_FoundationsRL_EluderUCB_IsStructuredBanditProcess
import Definitions.hex_08.hex_f1.Def_FoundationsRL_EluderUCB_IsEmpiricalMinimizer
import Definitions.hex_19.hex_92.Def_FoundationsRL_EluderUCB_confidenceSet

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.EluderUCB

theorem lemma_10_realized {Ω Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (F : Set (Act → ℝ)) (hfin : F.Finite)
    (hF : ∀ f ∈ F, Measurable f ∧ ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (hstar : meanReward M ∈ F) (T : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (fhat : ℕ → Ω → Act → ℝ)
    (hproc : IsStructuredBanditProcess P 𝓗 M T π r)
    (hmin : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T,
      IsEmpiricalMinimizer F (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) :
    P {ω | ¬ ((∀ t ∈ Finset.Icc 1 T,
          meanReward M ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) t (fhat t ω)) ∧
        ∀ τ ∈ Finset.Icc 1 T,
          ∀ f ∈ confidenceSet F (8 * Real.log (F.ncard / δ))
            (fun i => π i ω) (fun i => r i ω) τ (fhat τ ω),
            ∑ t ∈ Finset.Ico 1 τ, (f (π t ω) - meanReward M (π t ω)) ^ 2 ≤
              4 * (8 * Real.log (F.ncard / δ)))} ≤ ENNReal.ofReal δ := by sorry

end FoundationsRL.EluderUCB
