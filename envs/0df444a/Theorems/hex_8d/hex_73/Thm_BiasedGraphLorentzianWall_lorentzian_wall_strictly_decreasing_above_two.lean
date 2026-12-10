-- Prove2me | Theorems.hex_8d.hex_73.Thm_BiasedGraphLorentzianWall_lorentzian_wall_strictly_decreasing_above_two
-- name    : BiasedGraphLorentzianWall.lorentzian_wall_strictly_decreasing_above_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:57:42.087238+00:00
-- url     : https://prove2.me/theorems/8d73f816-0d77-5135-9826-1d05c46e767f
-- title:
--   Lorentzian wall strictly decreasing above two: Theorem 2.1 (Strict monotonicity and asymptotic floor `2` of the simplex wall `2r / (r - 1)`):
-- statement:
--   Theorem 2.1 (Strict monotonicity and asymptotic floor `2` of the simplex wall `2r / (r - 1)`):
--       For every `r >= 2`, `2(r+1) / r < 2r / (r - 1)` (cleared: `2(r+1)(r-1) < 2r^2`) and
--       `2r / (r - 1) > 2` (cleared: `2r > 2(r - 1)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.lorentzian_wall_strictly_decreasing_above_two` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L43-L52

theorem BiasedGraphLorentzianWall.lorentzian_wall_strictly_decreasing_above_two (r : Int) (hr : r ≥ 2) :
    2 * (r + 1) * (r - 1) < 2 * r * r ∧ 2 * r > 2 * (r - 1) := by sorry
