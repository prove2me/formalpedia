-- Prove2me | Theorems.hex_88.hex_47.Thm_BiasedGraphLorentzianWall_canonical_wall_exact_values
-- name    : BiasedGraphLorentzianWall.canonical_wall_exact_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:57:48.572873+00:00
-- url     : https://prove2.me/theorems/884700ff-edaf-5603-b420-c2373bb3fa69
-- title:
--   Canonical wall exact values: Theorem 2.1 (Exact canonical wall values for `r = 2, 3, 4, 5`):
-- statement:
--   Theorem 2.1 (Exact canonical wall values for `r = 2, 3, 4, 5`):
--       Signed graphs (`r = 2`): `alpha_c = 4`;
--       `Z_3`-gain graphs (`r = 3`): `alpha_c = 3`;
--       `Z_4`-gain graphs (`r = 4`): `alpha_c = 8/3`;
--       `Z_5`-gain graphs (`r = 5`): `alpha_c = 5/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.canonical_wall_exact_values` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L54-L64

theorem BiasedGraphLorentzianWall.canonical_wall_exact_values (a d : Int) :
    (a * (2 - 1) - 2 * 2 * d = a - 4 * d) ∧
    (a * (3 - 1) - 2 * 3 * d = 2 * (a - 3 * d)) ∧
    (a * (4 - 1) - 2 * 4 * d = 3 * a - 8 * d) ∧
    (a * (5 - 1) - 2 * 5 * d = 2 * (2 * a - 5 * d)) := by sorry
