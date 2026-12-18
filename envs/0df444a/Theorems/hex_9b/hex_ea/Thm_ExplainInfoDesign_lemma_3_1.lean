-- Prove2me | Theorems.hex_9b.hex_ea.Thm_ExplainInfoDesign_lemma_3_1
-- name    : ExplainInfoDesign.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:33.282853+00:00
-- url     : https://prove2.me/theorems/9beae041-b2af-5bcc-9c6b-9409614048ee
-- title:
--   Lemma 3.1 — under the uniform prior a 3-interval partition keeps 2/3 of a two-signal policy on an interval
-- statement:
--   **Lemma 3.1.** Let $[b_{i-1},b_i]$ be an interval where the optimal policy $\pi^*$ sends two signals. Under uniform prior, there exists a $(K=3)$-partitional policy $\pi_{K=3}$ on $[b_{i-1},b_i]$ such that the conditional expected utility satisfies $U_{[b_{i-1},b_i]}(\pi_{K=3})\ge\frac23U_{[b_{i-1},b_i]}(\pi^*)$.
--
--   Formally: for $0\le b<b'\le1$, an upper semicontinuous $u$ with values in $[0,1]$ and any 2-signaling scheme $\pi$, there is a 3-interval-partitional policy on $[b,b']$ whose expected utility under the conditional prior $\mathrm{Uniform}[b,b']$ is at least $\frac23$ of that of $\pi$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - generalization: π* the optimal policy on one of its bi-pooling intervals → any 2-signaling scheme on [b, b′]; reason: the proof uses only Bayes plausibility and Claim A.1 on the normalized interval; the paper's π* restricted to [b_{i−1}, b_i] is one instance
--   - encoding: conditional expected utility U_{[b_{i−1}, b_i]} → expected utility under the conditional prior Uniform[b, b′] = (b′ − b)^{-1} · Lebesgue on [b, b′]; reason: the uniform prior conditioned on the interval
--   - encoding: a bi-pooling interval [b_{i−1}, b_i] → 0 ≤ b < b′ ≤ 1; reason: a zero-length interval has no conditional prior
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 3.1, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 3.1** (arXiv:2508.14196v4, p. 13). Let `[b, b'] ⊆ [0, 1]` (`b < b'`) be an interval
where a policy `π*` sends two signals. Under the uniform prior there is a `(K = 3)`-partitional
policy `π_{K=3}` on `[b, b']` whose conditional expected utility satisfies
`U_{[b,b']}(π_{K=3}) ≥ (2/3) U_{[b,b']}(π*)`.

**Formalization Note.** The conditional expected utility on `[b, b']` is the expected utility
under the conditional prior `Uniform[b, b']`; `π*` is any two-signal scheme there (the paper's
optimal policy on one of its bi-pooling intervals is one). -/
theorem lemma_3_1 (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (b b' : ℝ) (hb : 0 ≤ b)
    (hbb' : b < b') (hb' : b' ≤ 1) (π : Scheme ℝ 2) :
    ∃ π₃ : Scheme ℝ 3, IsIntervalPartitionalOn b b' 3 π₃ ∧
      (2 / 3 : ℝ) * expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π ≤
        expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π₃ := by sorry

end ExplainInfoDesign
