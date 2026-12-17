-- Prove2me | Theorems.hex_a5.hex_ec.Thm_WaterFillingMinimax_lemma_3
-- name    : WaterFillingMinimax.lemma_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:25:42.746692+00:00
-- url     : https://prove2.me/theorems/a5ec0bd0-1751-5e9b-9e47-b8c6ff4e6c68
-- title:
--   Lemma 3 — nestification of a sequence with only active edges and nondecreasing heights majorizes water-filling
-- statement:
--   Let $E^{(2)}\in\mathcal E_{n,m,q}$ be a sequence with two properties under water-filling: it has no inactive edges ($x_t(i)>0$ for every $i\in N_t$), and its online nodes arrive in non-decreasing height order ($h_1\le\cdots\le h_m$). Let $E^{(3)}$ be the nested sequence induced by $E^{(2)}$ (Definition 5). Then $E^{(3)}\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ and $\mathrm{WF}(E^{(2)})\preceq\mathrm{WF}(E^{(3)})$.
--
--   Differences from the source:
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 3, p. 15

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 3** (Nestification; Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is
Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 3, p. 15). Let `E^{(2)} ∈ E_{n,m,q}` be a
sequence which under the water-filling allocation has no inactive edges (`x_t(i) > 0` for every
`i ∈ N_t`) and whose online nodes arrive in non-decreasing height order (`h_1 ≤ ⋯ ≤ h_m`,
Definition 7). Then the nested sequence `E^{(3)} ∈ E^nest_{n,m,q}` induced by `E^{(2)}`
(Definition 5) satisfies `WF(E^{(2)}) ⪯ WF(E^{(3)})`.

Formalization Note: `E^{(3)} = inducedNested E2`; its membership in `E^nest_{n,m,q}`, asserted by
the statement's "`E^{(3)} ∈ E^nest_{n,m,q}`", is the first conclusion. Heights are `height E2`. -/
theorem lemma_3 {n m : ℕ} {q : ℝ} (E2 : Fin m → Request n) (hE : E2 ∈ seqClass n m q)
    (hact : ∀ (t : Fin m) (i : Fin n), i ∈ (E2 t).N → 0 < wfAlloc E2 t i)
    (hmono : Monotone (height E2)) :
    inducedNested E2 ∈ nestClass n m q ∧ Majorized (WF E2) (WF (inducedNested E2)) := by sorry

end WaterFillingMinimax
