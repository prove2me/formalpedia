-- Prove2me | Theorems.hex_90.hex_9e.Thm_KIIDEdgeMatch_theorem_3_1
-- name    : KIIDEdgeMatch.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:29.906511+00:00
-- url     : https://prove2.me/theorems/909ef9ec-da80-5aad-884a-6a698a43c0e1
-- title:
--   Theorem 3.1 — a 0.6342-competitive online algorithm, 0.6383 when the type-graph has a perfect matching
-- statement:
--   **Theorem 3.1.** There is a $0.6342$-competitive algorithm for online matching with KIID edge arrivals. Moreover, if the type-graph admits a perfect matching, the ratio improves to $0.6383$.
--
--   Formally: there are one online algorithm $A$, which may use the type-graph $G$ offline, and a threshold $N$ such that every type-graph $G$ with $\nu(G)\ge N$ has $\mathbb E[\mathrm{ALG}_A]\ge 0.6342\cdot\mathbb E[\mathrm{OPT}]$, and $\mathbb E[\mathrm{ALG}_A]\ge 0.6383\cdot\mathbb E[\mathrm{OPT}]$ if $G$ admits a perfect matching.
--
--   Differences from the source:
--   - reading: 'we assume that n and m are sufficiently large' (p. 7) and footnote 5 (o(1) terms omitted) → ∃ N, ∀ type-graph G with ν(G) ≥ N (m ≥ ν(G) follows); reason: the paper's standing convention for 'α-competitive'; each proof's final bound exceeds the printed constant, which absorbs the omitted o(1)
--   - reading: 'There is a 0.6342-competitive algorithm … Moreover … the ratio can be improved to 0.6383' → one algorithm A (a function of the type-graph) achieves both bounds; reason: the paper's algorithm is Boosted Suggested Matching with parameters chosen from G offline; one algorithm for both parts implies the reading with two algorithms
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
--   - encoding: every type-graph G(V, E) → finite types `V E : Type u` with a `TypeGraph V E`; reason: every finite instance is isomorphic to one in any universe
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Theorem 3.1, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Theorem 3.1** (arXiv:2606.16537v1, p. 11, PDF 12): there is a 0.6342-competitive algorithm
for online matching with KIID edge arrivals; moreover, if the type-graph admits a perfect matching,
the ratio improves to 0.6383. Read with the paper's standing convention that `n = ν(G)` is
sufficiently large (p. 7, footnote 5): one online algorithm `A`, which may use the type-graph `G`
offline, and one threshold `N` such that every instance with `ν(G) ≥ N` has
`E[ALG_A] ≥ 0.6342 · E[OPT]`, and `E[ALG_A] ≥ 0.6383 · E[OPT]` if `G` has a perfect matching. -/
theorem theorem_3_1 :
    ∃ A : ∀ {V E : Type u} [Fintype V] [Fintype E], TypeGraph V E → OnlineAlg E,
    ∃ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E), N ≤ G.nu →
      0.6342 * G.expOpt ≤ G.expAlg (A G) ∧
        (G.HasPerfectMatching → 0.6383 * G.expOpt ≤ G.expAlg (A G)) := by sorry

end KIIDEdgeMatch
