-- Prove2me | Theorems.hex_62.hex_97.Thm_ReuseNPG_Rate_lemma_6
-- name    : ReuseNPG.Rate.lemma_6
-- status  : Open
-- author  : @mikedeng1
-- created : 2026-10-21T00:31:04.804932+00:00
-- url     : https://prove2.me/theorems/6297a114-0368-4d31-8e18-542618a10b53
-- title:
--   Lemma 6, p. 12 — fresh-gradient and inverse-Fisher cross moment
-- statement:
--   Let a finite discounted MDP, a differentiable policy family, and an RNPG run with batch size $B\ge1$, gradient reuse size $K\ge1$, positive Fisher regularization, and a compact convex parameter set satisfy Assumptions 1 and 2. The run uses independent fresh gradient and Fisher batches. Suppose its iterates converge almost surely to $\bar\theta$ in the interior of the parameter set, and let $\mathcal G$ be the Hurwitz linearization matrix.
--
--   For the noise terms $L_i$ and $R_i$ of Lemmas 4 and 5, as $n,m\to\infty$ simultaneously, almost surely,
--
--   $$
--   \frac1m\sum_{i=n}^{n+m-1}
--   \mathbb E[L_iR_i^T\mid\mathcal F_n]\longrightarrow0.
--   $$
--
--   The result isolates a vanishing cross moment between the fresh-gradient fluctuation and the random preconditioner fluctuation.
--
--   **Formalization Note** State and action spaces are finite and nonempty, the parameter dimension is positive, and $\bar\theta\in\operatorname{interior}\Theta$ is added to exclude a false boundary Gaussian claim. A separate Fisher batch realizes Assumption 1(A.1.7); early iterations average the batches available. Conditional expectations are entrywise given $\mathcal F_n$.
-- source:
--   Lin, Wang & Zhou, Reusing historical trajectories in natural policy gradient via importance sampling, arXiv:2403.00675v2, p. 12, Lemma 6; Appendix A.9, p. 24

import Mathlib
import Definitions.hex_78.hex_63.Def_ReuseNPG_Rate_Model

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace ReuseNPG.Rate

/-- Lemma 6, p. 12: the Lₙ–Rₙ conditional cross covariance vanishes. -/
theorem lemma_6 {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Nonempty S] [Nonempty A] {d B K : ℕ} (hd : 0 < d) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (M : MDP S A) (hM : M.Standing) (π : E d → S → A → ℝ)
    (hπ : IsPolicyFamily π) (Θ : Set (E d)) (α : ℕ → ℝ)
    (ε : ℝ) (hε : 0 < ε) (θ0 : E d) (hθ0 : θ0 ∈ Θ)
    {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (θ : ℕ → Ω → E d) (ξ ζ : ℕ → Ω → Fin B → S × A)
    (hrun : IsRNPGRun (K := K) M π Θ α ε θ0 P ℱ θ ξ ζ)
    (hA1 : Assumption1 M π Θ α) (θbar : E d) (Gm : DMat d)
    (hA2 : Assumption2 (B := B) M π Θ α ε P θ θbar Gm)
    (hθbar_int : θbar ∈ interior Θ) :
    CesaroCondLimit P ℱ
      (fun i ω => outer (Lnoise (B := B) (K := K) M π ε θ ξ i ω)
        (Rnoise (B := B) (K := K) M π ε θ ξ ζ i ω))
      0 := by sorry

end ReuseNPG.Rate
