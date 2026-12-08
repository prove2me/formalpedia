-- Prove2me | Theorems.hex_87.hex_32.Thm_ChanTomoPT_corollary_6_4
-- name    : ChanTomoPT.corollary_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:33.289749+00:00
-- url     : https://prove2.me/theorems/87328329-4680-5ecd-a4d0-37607454da5f
-- title:
--   Corollary 6.4 (corrected: d2 ≥ 2) — Choi lower bound (rd2/d1−1)²/(32·38404²ε²) for error ε/160
-- statement:
--   Let $d_1,d_2,r$ be positive integers with $d_1<rd_2\le2d_1$, $d_2\ge2$. Suppose $\varepsilon\le\frac1{160d_1}$ and $rd_2-d_1\ge64\cdot38404^2$. Then tomography of an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ to within Choi trace norm error $\varepsilon/160$ with probability at least $2/3$ uses at least $\frac1{32\cdot38404^2}\cdot\frac{(rd_2/d_1-1)^2}{\varepsilon^2}$ queries.
--
--   Differences from the source:
--   - correction: positive integers d1, d2, r → d2 ≥ 2; reason: for d2 = 1 the class QChan^r_{d1,1} is the single channel ρ ↦ tr ρ, learned with 0 queries; counterexample d2 = 1, r = 2 d1 with d1 ≥ 64·38404²; the proof of Theorem 6.2 calls d2 = 1 trivial and every packing net assumes d2 > 1 (pp. 37-64)
--   - encoding: tomography algorithm using n queries → SeqTomography: any sequential tester (Definition 2.11, arbitrary outcome type) with arbitrary linear maps as estimates; reason: covers every adaptive coherent algorithm, as the page does
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Corollary 6.4, p. 65

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Corollary 6.4** (corrected: `d2 ≥ 2`; arXiv:2604.17369v2, Corollary 6.4, p. 65). Let
`d1, d2, r` be positive integers with `d1 < r d2 ≤ 2 d1`. Suppose `ε ≤ 1/(160 d1)` and
`r d2 − d1 ≥ 64 · 38404²`. Then tomography of an unknown channel `E ∈ QChan^r_{d1,d2}` to within
Choi trace norm error `ε/160` with probability at least `2/3` uses at least
`(r d2 / d1 − 1)² / (32 · 38404² ε²)` queries to `E`.

Correction: `d2 ≥ 2` (for `d2 = 1` the class is the single channel `ρ ↦ tr ρ`). Tomography is by
any sequential tester (Definition 2.11) with arbitrary estimates. -/
theorem corollary_6_4 (d1 d2 r : ℕ) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2) (hhi : r * d2 ≤ 2 * d1)
    (ε : ℝ) (hε : ε ≤ 1 / (160 * d1)) (hgap : (64 * 38404 ^ 2 : ℝ) ≤ ((r * d2 : ℕ) : ℝ) - d1) :
    ∀ n : ℕ, SeqTomography (QChan r d1 d2) (fun F E => choiDist F E) (ε / 160) n →
      1 / (32 * 38404 ^ 2) * ((((r * d2 : ℕ) : ℝ) / d1 - 1) ^ 2 / ε ^ 2) ≤ n := by sorry

end ChanTomoPT
