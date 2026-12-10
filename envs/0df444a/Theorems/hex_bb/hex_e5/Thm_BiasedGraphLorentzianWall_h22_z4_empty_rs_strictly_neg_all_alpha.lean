-- Prove2me | Theorems.hex_bb.hex_e5.Thm_BiasedGraphLorentzianWall_h22_z4_empty_rs_strictly_neg_all_alpha
-- name    : BiasedGraphLorentzianWall.h22_z4_empty_rs_strictly_neg_all_alpha
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:46.601893+00:00
-- url     : https://prove2.me/theorems/bbe5da8a-47f8-5b9e-96e0-bfc4dcb64285
-- title:
--   H22 z4 empty rs strictly neg all alpha: Theorem 4.1(c) (`Z_4`-gain `H_{2,2}^{Z_4}` EMPTY Real Stability for ALL `alpha > 0`):
-- statement:
--   Theorem 4.1(c) (`Z_4`-gain `H_{2,2}^{Z_4}` EMPTY Real Stability for ALL `alpha > 0`):
--       At the single constant integer vector `x* = (3, -3, -1, 0, -3, -2, 2, 3)`,
--       `Delta_{2,5} P(x*; alpha) = -81 * alpha^2 < 0` for EVERY `alpha > 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.h22_z4_empty_rs_strictly_neg_all_alpha` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L186-L193

theorem BiasedGraphLorentzianWall.h22_z4_empty_rs_strictly_neg_all_alpha (a : Int) (ha : a > 0) :
    -(81 * a * a) < 0 := by sorry
