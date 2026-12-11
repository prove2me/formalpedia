-- Prove2me | Theorems.hex_6c.hex_d0.Thm_WeightedUnionClosed_witness_n15_L2_beats_half
-- name    : WeightedUnionClosed.witness_n15_L2_beats_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:38:05.410813+00:00
-- url     : https://prove2.me/theorems/6cd0054e-3a38-5638-ae94-7cc2d0d3e93a
-- title:
--   Witness n15 L2 beats half: Concrete Witness Theorem 3.4 (`n = 15, L = 2` Beats Frankl's `1/2` Threshold):
-- statement:
--   Concrete Witness Theorem 3.4 (`n = 15, L = 2` Beats Frankl's `1/2` Threshold):
--       For `k = 5, r = 2` (`n = 15`), `|F_1| = 5^5 - 1 + 2^10 - 1 = 4147`,
--       `cnt_x = 5^4 + 2^10 - 1 = 1648`, `cnt_y = 3 * 5^4 + 2^9 - 1 = 2386`,
--       `c_2 = cnt_y - cnt_x = 738`, `W = 4147 + 738 = 4885`,
--       and EVERY element has exact rational frequency `2386 / 4885 < 1 / 2`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.witness_n15_L2_beats_half` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L360-L373

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.witness_n15_L2_beats_half :
    let sizeF1 := (2 ^ 2 + 1) ^ 5 - 1 + 2 ^ 10 - 1
    let cntX := (2 ^ 2 + 1) ^ 4 + 2 ^ 10 - 1
    let cntY := (2 ^ 1 + 1) * (2 ^ 2 + 1) ^ 4 + 2 ^ 9 - 1
    let c2 := cntY - cntX
    let W := sizeF1 + c2
    sizeF1 = 4147 ∧ cntX = 1648 ∧ cntY = 2386 ∧ c2 = 738 ∧ W = 4885 ∧
    cntX + c2 = cntY ∧ 2 * cntY < W := by sorry
