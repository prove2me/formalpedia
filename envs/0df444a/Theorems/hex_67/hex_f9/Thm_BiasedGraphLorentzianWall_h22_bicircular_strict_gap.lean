-- Prove2me | Theorems.hex_67.hex_f9.Thm_BiasedGraphLorentzianWall_h22_bicircular_strict_gap
-- name    : BiasedGraphLorentzianWall.h22_bicircular_strict_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:52.394542+00:00
-- url     : https://prove2.me/theorems/67f93b9e-8348-564a-943e-69d1d0347c57
-- title:
--   H22 bicircular strict gap: Theorem 4.1(d) (Bicircular `H_{2,2}` strict gap between Real Stability and Lorentzian wall):
-- statement:
--   Theorem 4.1(d) (Bicircular `H_{2,2}` strict gap between Real Stability and Lorentzian wall):
--       At `x* = (3, 3, 3, 3, -2, 2, -1, -1)`, `Delta_{4,5} P(x*; alpha) = -9 * alpha^2 * (198*alpha - 467)`,
--       which is strictly negative on `(467/198, 8/3]`, with `467/198 < 8/3` (`467 * 3 = 1401 < 1584 = 198 * 8`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.h22_bicircular_strict_gap` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L195-L207

theorem BiasedGraphLorentzianWall.h22_bicircular_strict_gap (a d : Int) (ha : a > 0) (hd : d > 0) (hgt : 198 * a > 467 * d) :
    467 * 3 < 198 * 8 ∧ -(9 * a * a * (198 * a - 467 * d)) < 0 := by sorry
