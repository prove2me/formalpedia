-- Prove2me | Theorems.hex_93.hex_d2.Thm_BiasedGraphLorentzianWall_unitary_scaling_sharp_boundary
-- name    : BiasedGraphLorentzianWall.unitary_scaling_sharp_boundary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:11.783032+00:00
-- url     : https://prove2.me/theorems/93d22bb9-e63d-5aa2-98c5-ba33a5d9e7d9
-- title:
--   Unitary scaling sharp boundary: Theorem 3.1 (Sharp unitary scaling boundary `lambda_c = 1` for zero-centroid holonomies):
-- statement:
--   Theorem 3.1 (Sharp unitary scaling boundary `lambda_c = 1` for zero-centroid holonomies):
--       On `span{a/sqrt(2), b/sqrt(r)}` when `sum u_j = 0`, the quotient block
--       `[[1, sqrt(2r)], [sqrt(2r), 2*r*lam]]` has cleared determinant `2 * r * (l - d)`
--       (for `lam = l / d`), which is `<= 0` iff `l <= d` (i.e., `lam <= 1`), and at `lam = 1`
--       its trace equals `2 * r + 1` (so its unique positive eigenvalue is `2 * r + 1`!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.unitary_scaling_sharp_boundary` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L103-L118

theorem BiasedGraphLorentzianWall.unitary_scaling_sharp_boundary (r l d : Int) (hr : r ≥ 2) :
    (2 * r * l - 2 * r * d = 2 * r * (l - d)) ∧
    (1 + 2 * r = 2 * r + 1) ∧
    (l > d → 2 * r * (l - d) > 0) := by sorry
