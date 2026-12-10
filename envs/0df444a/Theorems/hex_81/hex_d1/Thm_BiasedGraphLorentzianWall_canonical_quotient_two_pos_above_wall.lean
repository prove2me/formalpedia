-- Prove2me | Theorems.hex_81.hex_d1.Thm_BiasedGraphLorentzianWall_canonical_quotient_two_pos_above_wall
-- name    : BiasedGraphLorentzianWall.canonical_quotient_two_pos_above_wall
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:57:36.618747+00:00
-- url     : https://prove2.me/theorems/81d16ab2-7bcc-5e3e-b775-27c1a5ac042b
-- title:
--   Canonical quotient two pos above wall: Theorem 2.1 (Strict Lorentzian wall violation above `2r / (r - 1)`): Whenever
-- statement:
--   Theorem 2.1 (Strict Lorentzian wall violation above `2r / (r - 1)`): Whenever
--       `a * (r - 1) > 2 * r * d`, the quotient block has strictly positive determinant and
--       strictly positive trace `a * (r - 1) + d > 0`, forcing two strictly positive eigenvalues.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.canonical_quotient_two_pos_above_wall` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L32-L41

theorem BiasedGraphLorentzianWall.canonical_quotient_two_pos_above_wall
    (r a d : Int) (hr : r ≥ 2) (ha : a > 0) (hd : d > 0)
    (hgt : a * (r - 1) > 2 * r * d) :
    a * (r - 1) - 2 * r * d > 0 ∧ a * (r - 1) + d > 0 := by sorry
