-- Prove2me | Theorems.hex_9e.hex_2a.Thm_ExplainInfoDesign_lemma_5_2
-- name    : ExplainInfoDesign.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:32.952322+00:00
-- url     : https://prove2.me/theorems/9e2a8358-9b3c-5142-9d62-92cd96d0feba
-- title:
--   Lemma 5.2 — Algorithm 1 turns a bi-pooling policy with K signals into a K-partitional policy with at least half its utility
-- statement:
--   **Lemma 5.2** (corollary of the analysis in Section 4.1.1). For any bi-pooling policy $\pi^*$ with $K$ signals, Algorithm 1 returns a $K$-partitional policy $\pi_A$ satisfying $U(\pi_A)\ge\frac12U(\pi^*)$.
--
--   Formally, for a continuous prior $F$ on $[0,1]$ (absolutely continuous, full support), an upper semicontinuous $u$ with values in $[0,1]$, and a bi-pooling $K$-signaling scheme $\pi^*$ with interval structure $(n,b,\mathrm{part})$: the cutoffs $c_i$ of lines 7-10 exist; for every choice of them a $K$-signaling scheme sending one signal on each interval cut out by $\{b_i\}\cup\{c_i\}$ exists; and every such output $\pi_A$ is $K$-interval-partitional with $2U(\pi_A)\ge U(\pi^*)$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - reading: Algorithm 1 "returns" π_A → the cutoffs exist, an output scheme with exactly the cut points {b_i} ∪ {c_i} exists for every choice of cutoffs, and every output satisfies the conclusion; reason: line 8/10 "find c_i" is a choice; existence of c_i (strict monotonicity of the conditional mean) is part of "returns"; running time is not part of the lemma
--   - reading: π* sends two signals with means μ_{i,1} < μ_{i,2} → two signals of positive probability with distinct posterior means; two signals with equal means are treated as one signal (the interval is kept); reason: equal means give the same utility as a single signal, and no cutoff exists for them
--   - encoding: conditional probabilities p_{i,1}, p_{i,2} in line 7 → unconditional signal probabilities; reason: both are divided by the same positive F((b_{i−1}, b_i))
--   - encoding: U(π_A) ≥ U(π*)/2 → U(π*) ≤ 2 U(π_A); reason: the same inequality
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 5.2, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
import Definitions.hex_93.hex_3d.Def_ExplainInfoDesign_Algorithm1
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 5.2** (corollary of the analysis in Section 4.1.1; arXiv:2508.14196v4, p. 25). For any
bi-pooling policy `π*` with `K` signals, Algorithm 1 returns a `K`-partitional policy `π_A`
satisfying `U(π_A) ≥ U(π*)/2`.

Formally, for a continuous prior `F` on `[0, 1]` and a bi-pooling `π*` with interval structure
`(n, b, part)`: the cutoffs of lines 7-10 exist; for every choice of them a `K`-signaling scheme
sending one signal on each resulting interval exists; and every such output `π_A` is
`K`-interval-partitional with `2 U(π_A) ≥ U(π*)`. -/
theorem lemma_5_2 (F : Measure ℝ) (hF : IsContinuousPrior stateInterval F) (u : ℝ → ℝ)
    (hu : IsUtility stateInterval u) (K n : ℕ) (π : Scheme ℝ K) (b : ℕ → ℝ)
    (part : Fin K → Fin n) (hπ : IsBiPoolingWith F π n b part) :
    (∃ c : Fin n → ℝ, IsAlg1Cutoffs F u π b part c) ∧
    (∀ c : Fin n → ℝ, IsAlg1Cutoffs F u π b part c →
      ∃ πA : Scheme ℝ K, IsAlg1Output F u π b part c πA) ∧
    ∀ (c : Fin n → ℝ) (πA : Scheme ℝ K), IsAlg1Output F u π b part c πA →
      IsIntervalPartitional K πA ∧ expUtil F u π ≤ 2 * expUtil F u πA := by sorry

end ExplainInfoDesign
