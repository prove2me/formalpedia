-- Prove2me | Theorems.hex_be.hex_33.Thm_WaterFillingMinimax_proposition_1
-- name    : WaterFillingMinimax.proposition_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:25:12.238184+00:00
-- url     : https://prove2.me/theorems/be33fc87-0efb-5411-8607-ee724caa812f
-- title:
--   Proposition 1 — pruning water-filling-inactive edges leaves $\mathrm{WF}(E)$ unchanged
-- statement:
--   For every $E\in\mathcal E_{n,m,q}$, let $E^{(1)}$ be the sequence obtained by deleting the inactive edges (Step 1 of Algorithm 1). Then $\mathrm{WF}(E)=\mathrm{WF}(E^{(1)})$.
--
--   Differences from the source:
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Proposition 1, p. 13

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Proposition 1** (Invariance under Inactive Edge Removal; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Proposition 1,
p. 13). For every `E ∈ E_{n,m,q}`, the sequence `E^{(1)}` obtained by deleting the inactive edges
(Step 1 of Algorithm 1: `N^{(1)}_t = N_t \ {i ∈ N_t | x_t(i) = 0}`, `q^{(1)}_t = q_t`, where
`(x_t)` is water-filling on `E`) satisfies `WF(E) = WF(E^{(1)})`.

Formalization Note: `alg1Step1 E` is `E^{(1)}`; online nodes are `Fin m`. -/
theorem proposition_1 {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    WF E = WF (alg1Step1 E) := by sorry

end WaterFillingMinimax
