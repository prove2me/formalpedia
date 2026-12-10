-- Prove2me | Theorems.hex_9c.hex_56.Thm_BiasedGraphLorentzianWall_canonical_quotient_det_iff
-- name    : BiasedGraphLorentzianWall.canonical_quotient_det_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:57:30.158339+00:00
-- url     : https://prove2.me/theorems/9c56c790-8440-535c-867e-063a2271585e
-- title:
--   Canonical quotient det iff: Theorem 2.1 (Exact `2x2` quotient block determinant): For `r >= 2` nonempty bridge
-- statement:
--   Theorem 2.1 (Exact `2x2` quotient block determinant): For `r >= 2` nonempty bridge
--       equivalence classes and rational parameter `alpha = a / d` (`d > 0`), clearing denominators
--       on the quotient block `[[1, sqrt(2r)], [sqrt(2r), alpha*(r-1)]]` yields the exact
--       determinant numerator `a * (r - 1) - 2 * r * d`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.canonical_quotient_det_iff` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L22-L30

theorem BiasedGraphLorentzianWall.canonical_quotient_det_iff (r a d : Int) (hr : r ≥ 2) (hd : d > 0) :
    a * (r - 1) - 2 * r * d ≤ 0 ↔ a * (r - 1) ≤ 2 * r * d := by sorry
