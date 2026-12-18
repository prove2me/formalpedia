-- Prove2me | Theorems.hex_94.hex_6d.Thm_GeneralQPA_theorem_S5_18
-- name    : GeneralQPA.theorem_S5_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:41.999425+00:00
-- url     : https://prove2.me/theorems/946d107d-c792-5071-9d88-b7c60013e4cf
-- title:
--   Theorem S5.18 — log-supermodularity of skew Schur polynomials
-- statement:
--   Let $[\lambda_1],[\lambda_2],[\nu_1],[\nu_2]$ be Young diagrams with $(\nu_1)_i\le(\lambda_1)_i$ and $(\nu_2)_i\le(\lambda_2)_i$ for all rows $i$, and let $[\lambda_{\max}],[\lambda_{\min}],[\nu_{\max}],[\nu_{\min}]$ be the rowwise maxima and minima. Then for $p\in\mathbb R^d_{\ge0}$,
--
--   $$s_{[\lambda_{\max}]\setminus[\nu_{\max}]}(p)\,s_{[\lambda_{\min}]\setminus[\nu_{\min}]}(p)\ge s_{[\lambda_1]\setminus[\nu_1]}(p)\,s_{[\lambda_2]\setminus[\nu_2]}(p),$$
--
--   where $s_{[\lambda]\setminus[\nu]}$ is the skew Schur polynomial. This reproves a theorem of Lam–Postnikov–Pylyavskyy via generalized Young diagrams.
--
--   Differences from the source:
--   - reading: 'YDs' and p → ordinary Young diagrams (nonnegative nonincreasing rows) and p ∈ ℝ^d_{≥0}; reason: skew Schur polynomials of ordinary diagrams with nonnegative arguments
--   - encoding: the skew diagram [λ] ∖ [ν] → the gYD of boxes (i, j) with ν_i < j ≤ λ_i and its generalized Schur polynomial without constraint; reason: Remarks S5.2, S5.10
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.18, p. 47 (PDF 63)

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.18 (log-convexity of Schur polynomials), PDF 63. For Young diagrams with
`ν_1 ≤ λ_1`, `ν_2 ≤ λ_2` (rowwise) and the rowwise min/max diagrams,
`s_{[λ_max]∖[ν_max]}(p) s_{[λ_min]∖[ν_min]}(p) ≥ s_{[λ_1]∖[ν_1]}(p) s_{[λ_2]∖[ν_2]}(p)` (Eq. (S328)),
for `p ≥ 0`. -/
theorem theorem_S5_18 {d : ℕ} (l1 l2 n1 n2 : YD d) (hl1 : IsYD l1) (hl2 : IsYD l2)
    (hn1 : IsYD n1) (hn2 : IsYD n2) (hl1' : ∀ i, 0 ≤ l1 i) (hl2' : ∀ i, 0 ≤ l2 i)
    (hn1' : ∀ i, 0 ≤ n1 i) (hn2' : ∀ i, 0 ≤ n2 i)
    (h1 : ∀ i, n1 i ≤ l1 i) (h2 : ∀ i, n2 i ≤ l2 i) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    skewSchur (fun i => max (l1 i) (l2 i)) (fun i => max (n1 i) (n2 i)) p *
        skewSchur (fun i => min (l1 i) (l2 i)) (fun i => min (n1 i) (n2 i)) p ≥
      skewSchur l1 n1 p * skewSchur l2 n2 p := by sorry

end GeneralQPA
