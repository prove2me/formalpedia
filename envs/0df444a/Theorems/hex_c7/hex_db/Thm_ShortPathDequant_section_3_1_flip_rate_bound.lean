-- Prove2me | Theorems.hex_c7.hex_db.Thm_ShortPathDequant_section_3_1_flip_rate_bound
-- name    : ShortPathDequant.section_3_1_flip_rate_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:54.558774+00:00
-- url     : https://prove2.me/theorems/c7db2d64-370b-51e3-b901-df79ee45b26b
-- title:
--   Flip-rate bound $q_\eta\ge\eta/(2k)$
-- statement:
--   For every integer $k\ge1$ and every $\eta\in(0,1)$,
--   $$q_\eta=\frac{1-(1-\eta)^{1/k}}{2}\ \ge\ \frac{\eta}{2k}.$$
--
--   This converts the exponent $h(q_\eta)$ of Theorem 4.1 into the simplified exponent $h(\eta/(2k))$ of the introduction (Theorem 1.1).
--
--   Differences from the source: none.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Section 3.1, unnumbered flip-rate bound, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Flip-rate bound** (unnumbered), arXiv:2604.12131v1, Section 3.1, p. 14 (PDF 16):
for `k ≥ 1` and `η ∈ (0, 1)`, `q_η = (1 − (1 − η)^{1/k})/2 ≥ η/(2k)`. -/
theorem section_3_1_flip_rate_bound (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η / (2 * k) ≤ qEta k η := by sorry

end ShortPathDequant
