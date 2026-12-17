-- Prove2me | Theorems.hex_5e.hex_72.Thm_WaterFillingMinimax_proposition_2
-- name    : WaterFillingMinimax.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:25:58.515519+00:00
-- url     : https://prove2.me/theorems/5e72abad-b3b5-539d-8980-28b8e7016f39
-- title:
--   Proposition 2 — Step 2's height order preserves water-filling up to $\sim$
-- statement:
--   For every $E\in\mathcal E_{n,m,q}$, let $E^{(1)}$ be Step 1 of Algorithm 1. Let $E^{(2)}$ reorder its online nodes by the permutation $\sigma$ of Step 2: by water-filling height, with ties in reversed arrival order. Then $\mathrm{WF}(E^{(1)})\sim\mathrm{WF}(E^{(2)})$.
--
--   Differences from the source:
--   - reading: any sequence E^(1) ∈ E_{n,m,q} and E^(2) obtained via σ of Step 2 → E^(1) = alg1Step1 E, the Step-1 output of some E ∈ E_{n,m,q}, and σ computed from the heights of E^(1); reason: the superscript names Algorithm 1's Step-1 output, which is how Lemma 1's proof (p. 15) uses it; for an arbitrary E^(1) with inactive edges the claim fails (E^(1) = (({1},5), ({1,2},1)) gives WF = (5,1), sorted by height (5,1) → (5.5,0.5))
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Proposition 2, p. 15

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Proposition 2** (Invariance under Neighborhood Preserving Permutations; Banerjee,
Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*,
arXiv:2603.26893v1, Proposition 2, p. 15). For the sequence `E^{(1)}` of Algorithm 1 and the
sequence `E^{(2)}` obtained from it by reordering online nodes with the permutation `σ` of Step 2
(`h_t < h_s ⇒ σ(t) < σ(s)`, ties `h_t = h_s, t < s ⇒ σ(s) < σ(t)`), `WF(E^{(1)}) ∼ WF(E^{(2)})`.

Formalization Note: `E^{(1)}` is read as the Step-1 output `alg1Step1 E` of some `E ∈ E_{n,m,q}`
(the superscript of Algorithm 1), and `σ` is computed from the water-filling heights of `E^{(1)}`
(`alg1Step2 E`). For an arbitrary `E^{(1)}` with inactive edges the claim fails (see
MODERATION_NOTES); the paper uses it only for the pruned sequence (proof of Lemma 1, p. 15). -/
theorem proposition_2 {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    MajEquiv (WF (alg1Step1 E)) (WF (alg1Step2 E)) := by sorry

end WaterFillingMinimax
