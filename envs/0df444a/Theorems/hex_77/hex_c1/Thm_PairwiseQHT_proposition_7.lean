-- Prove2me | Theorems.hex_77.hex_c1.Thm_PairwiseQHT_proposition_7
-- name    : PairwiseQHT.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:20.935485+00:00
-- url     : https://prove2.me/theorems/77c17e17-dc79-5fe2-9262-5b18446a5b8b
-- title:
--   Proposition 7 — C_{N,k} ≥ (1 + √(1 − k/N))² and lim inf_{N→∞} C_{N,k} = 4 for every fixed k
-- statement:
--   For $2\le k\le N$ let $C_{N,k}=\inf\{C\ge0:\mathrm{Err}^{\mathrm{pg}}_N\le C\,\overline{\mathrm{Err}}^{\mathrm{pg}}_{N,k}$ for all positive semidefinite $A_1,\dots,A_N\}\in[0,\infty]$ (Eq. (D5)), with $\overline{\mathrm{Err}}^{\mathrm{pg}}_{N,k}$ the normalized $k$-wise PGM error (D3). Then
--   $$C_{N,k}\ \ge\ \Big(1+\sqrt{1-k/N}\Big)^2\qquad\text{(D6)},$$
--   and for every fixed $k\ge2$, $\liminf_{N\to\infty}C_{N,k}=4$ (D7).
--
--   Differences from the source:
--   - reading: "positive semidefinite operators A_1, …, A_N" (no dimension) → positive operators on ℂ^d for every finite d (EuclideanSpace ℂ (Fin d)); reason: positive semidefinite is matrix language; the regular-simplex witness lives in ℂ^{N−1}
--   - encoding: C_{N,k} = inf{C ≥ 0 : …} → pgmConst N k : ℝ≥0∞, the infimum over C ∈ ℝ≥0, ⊤ when no C is admissible; reason: the infimum lives in [0, ∞]; Lean's real sInf ∅ = 0 would make (D6) false
--   - encoding: lim inf_{N→∞} C_{N,k} for fixed k → Filter.liminf (fun N : ℕ => pgmConst N k) atTop in ℝ≥0∞; reason: the values for N < k (where (D3) is not used) do not affect a lim inf
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Proposition 7, p. 9

import Mathlib
import Definitions.hex_e4.hex_3c.Def_PairwiseQHT_KWise

open Filter
open scoped ENNReal

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 7 (PGM error of regular simplex), p. 9: for
`2 ≤ k ≤ N` the best constant `C_{N,k}` of the `k`-wise PGM reduction (Eq. (D5)) satisfies
`C_{N,k} ≥ (1 + √(1 − k/N))²` (D6), and for every fixed `k`, `lim inf_{N→∞} C_{N,k} = 4` (D7). -/
theorem proposition_7 :
    (∀ N k : ℕ, 2 ≤ k → k ≤ N →
      ENNReal.ofReal ((1 + Real.sqrt (1 - (k : ℝ) / N)) ^ 2) ≤ pgmConst N k) ∧
    (∀ k : ℕ, 2 ≤ k → liminf (fun N : ℕ => pgmConst N k) atTop = 4) := by sorry
