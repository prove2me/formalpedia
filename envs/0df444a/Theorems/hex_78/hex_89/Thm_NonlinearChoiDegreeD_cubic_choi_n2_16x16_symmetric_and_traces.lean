-- Prove2me | Theorems.hex_78.hex_89.Thm_NonlinearChoiDegreeD_cubic_choi_n2_16x16_symmetric_and_traces
-- name    : NonlinearChoiDegreeD.cubic_choi_n2_16x16_symmetric_and_traces
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:55.136978+00:00
-- url     : https://prove2.me/theorems/7889bbe8-23f1-5fbe-8b9e-b360d616d0df
-- title:
--   Cubic choi n2 16x16 symmetric and traces: Exact 16x16 kernel check of `6 * C(X^3)` at `n = 2`: symmetric, exact minimal polynomial
-- statement:
--   Exact 16x16 kernel check of `6 * C(X^3)` at `n = 2`: symmetric, exact minimal polynomial
--       `M*(M - 8I)*(M + I)*(M + 3I) = 0`, and exact power traces `Tr(M) = 12, Tr(M^2) = 216, Tr(M^3) = 1476`
--       uniquely fixing spectrum `{8^3, 0^5, (-1)^6, (-3)^2}` (`lambda_min = -3/6 = -1/2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.cubic_choi_n2_16x16_symmetric_and_traces` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L376-L386

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_choi_n2_16x16_symmetric_and_traces :
    let M2 := mat16Mul cubicC3N2 cubicC3N2
    let M3 := mat16Mul M2 cubicC3N2
    (∀ r c : Fin 16, cubicC3N2 r c = cubicC3N2 c r) ∧
    mat16Tr cubicC3N2 = 12 ∧
    mat16Tr M2 = 216 ∧
    mat16Tr M3 = 1476 := by sorry
