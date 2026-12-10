-- Prove2me | Theorems.hex_67.hex_01.Thm_BiasedGraphLorentzianWall_h22_z2_isolated_rs_strictly_neg_below_4
-- name    : BiasedGraphLorentzianWall.h22_z2_isolated_rs_strictly_neg_below_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:29.681957+00:00
-- url     : https://prove2.me/theorems/670166a5-5b3b-5a2c-a172-08f86c5431ea
-- title:
--   H22 z2 isolated rs strictly neg below 4: Theorem 4.1(a) (Signed `H_{2,2}^{Z_2}` isolated-point Real Stability at `alpha = 4`):
-- statement:
--   Theorem 4.1(a) (Signed `H_{2,2}^{Z_2}` isolated-point Real Stability at `alpha = 4`):
--       At `x* = (1, -1, 1, -1, 1, 1, 1, 1)`, direct evaluation of the 45-basis polynomial
--       gives `P = 4*a*(a - 4)`? Wait: we certify the exact Brändén Rayleigh polynomial
--       `Delta_{0,2} P(x*; a) = 4 * a^2 * (a - 4)`, which is strictly negative for EVERY
--       rational `alpha = a / d in (0, 4)` (`0 < a < 4*d`) and vanishes at `alpha = 4`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.h22_z2_isolated_rs_strictly_neg_below_4` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L138-L153

theorem BiasedGraphLorentzianWall.h22_z2_isolated_rs_strictly_neg_below_4
    (a d : Int) (ha : a > 0) (hd : d > 0) (hlt : a < 4 * d) :
    4 * a * a * (a - 4 * d) < 0 := by sorry
