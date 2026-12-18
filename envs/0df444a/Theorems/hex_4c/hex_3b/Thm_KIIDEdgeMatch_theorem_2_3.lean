-- Prove2me | Theorems.hex_4c.hex_3b.Thm_KIIDEdgeMatch_theorem_2_3
-- name    : KIIDEdgeMatch.theorem_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:54.275493+00:00
-- url     : https://prove2.me/theorems/4c3b4127-0674-5036-9214-1ac5cb7b7d9b
-- title:
--   Theorem 2.3 — Suggested Matching fed with M* is (1 − 1/e)-competitive, and this is tight
-- statement:
--   **Theorem 2.3.** Fed with the indicator solution defined by a maximum matching $M^*$, Suggested Matching achieves a competitive ratio of $1-1/e+o(1)$ for online matching with KIID edge arrivals, and the ratio is tight.
--
--   Formally: (a) for every type-graph $G$ and every maximum matching $M^*$, $\mathbb E[\mathrm{ALG}] \ge (1-1/e)\cdot\mathbb E[\mathrm{OPT}]$; (b) for every $\delta>0$ and every $N$ there is a type-graph $G$ with $\nu(G)\ge N$ such that for every maximum matching $M^*$, $\mathbb E[\mathrm{ALG}] \le (1-1/e+\delta)\cdot\mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - generalization: ratio 1 − 1/e + o(1) (for n large) → (a) E[ALG] ≥ (1 − 1/e)·E[OPT] on every instance, with no o(1) and no threshold; reason: the proof gives E[ALG] = n(1 − (1 − 1/m)^m) ≥ (1 − 1/e)n ≥ (1 − 1/e)E[OPT] on every instance; this implies the printed bound
--   - reading: 'the ratio is tight' → (b) ∀ δ > 0, ∀ N, ∃ G with ν(G) ≥ N such that every maximum matching M* gives E[ALG] ≤ (1 − 1/e + δ)·E[OPT]; reason: tightness of an asymptotic ratio under the n-large convention (the proof uses complete bipartite K_{n,n})
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
--   - encoding: every type-graph G(V, E) → finite types `V E : Type u` with a `TypeGraph V E`; reason: every finite instance is isomorphic to one in any universe
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Theorem 2.3, p. 10 (PDF 11), footnote 5

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Theorem 2.3** (arXiv:2606.16537v1, p. 10, PDF 11): fed with the indicator solution of a maximum
matching `M*`, Suggested Matching achieves a competitive ratio of `1 − 1/e + o(1)` for online
matching with KIID edge arrivals, and the ratio is tight.
(a) On every instance and for every maximum matching `M*`, `E[ALG] ≥ (1 − 1/e) · E[OPT]`.
(b) Tightness: for every `δ > 0` and every `N` there is an instance with `ν(G) ≥ N` on which, for
every maximum matching `M*`, `E[ALG] ≤ (1 − 1/e + δ) · E[OPT]`. -/
theorem theorem_2_3 :
    (∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E),
        G.IsMaxMatching M → (1 - 1 / Real.exp 1) * G.expOpt ≤ G.expAlg (suggestedAlg M)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
      ∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (G : TypeGraph V E), N ≤ G.nu ∧
        ∀ M : Finset E, G.IsMaxMatching M →
          G.expAlg (suggestedAlg M) ≤ (1 - 1 / Real.exp 1 + δ) * G.expOpt) := by sorry

end KIIDEdgeMatch
