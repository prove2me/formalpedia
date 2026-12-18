-- Prove2me | Theorems.hex_d4.hex_7b.Thm_WaterFillingMinimax_observation_6
-- name    : WaterFillingMinimax.observation_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:07.598485+00:00
-- url     : https://prove2.me/theorems/d47bcf8f-18e5-5cf3-96f3-6ef8080a6584
-- title:
--   Observation 6 — the upper-triangular sequence with quantities $\ell\in I_{n,q}$ has $\mathrm{WF}=H\ell$ and $\mathrm{OPT}=\ell$
-- statement:
--   Let $\ell\in I_{n,q}$, i.e. $\ell$ has positive nondecreasing entries with total $q$. Let $E$ have $m=n$ online nodes with $N_t=[n]\setminus[t-1]$ and $q_t=\ell(t)$. Then $E\in\mathcal E^{\mathrm{nest}}_{n,n,q}$, $\mathrm{WF}(E)=H\ell$ and $\mathrm{OPT}(E)=\ell$.
--
--   Differences from the source:
--   - encoding: H (1-based) → harmonicMatrix n (0-based); reason: index shift; same matrix
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Observation 6, p. 35

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Observation 6** (Existence of Worst-Case Allocation Sequences; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Observation 6,
p. 35). For arbitrary `ℓ ∈ I_{n,q}`, the nested sequence `E ∈ E^nest_{n,m,q}` with `m = n`,
`N_t = [n] \ [t - 1]` and `q_t = ℓ(t)` satisfies `WF(E) = Hℓ` and `OPT(E) = ℓ`.

Formalization Note: `E = upperTri ℓ` (`N_t = {t, …, n}`); its membership in `E^nest_{n,n,q}`,
asserted by the statement, is the first conclusion. `I_{n,q}` is `Inq n q` (positive entries,
total `q`, nondecreasing). -/
theorem observation_6 {n : ℕ} {q : ℝ} (ℓ : Fin n → ℝ) (hℓ : ℓ ∈ Inq n q) :
    upperTri ℓ ∈ nestClass n n q ∧ WF (upperTri ℓ) = (harmonicMatrix n).mulVec ℓ ∧
    OPT (upperTri ℓ) = ℓ := by sorry

end WaterFillingMinimax
