-- Prove2me | Theorems.hex_92.hex_51.Thm_BiasedGraphLorentzianWall_z2_z3_unique_wall_exceeds_3
-- name    : BiasedGraphLorentzianWall.z2_z3_unique_wall_exceeds_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:23.389069+00:00
-- url     : https://prove2.me/theorems/92515b51-c4ad-56ef-8697-ecc3c53c7d98
-- title:
--   Z2 z3 unique wall exceeds 3: Theorem 3.1 (Uniqueness of `Z_2` and `Z_3` for constant-weight `U(1)` Kirchhoff walls):
-- statement:
--   Theorem 3.1 (Uniqueness of `Z_2` and `Z_3` for constant-weight `U(1)` Kirchhoff walls):
--       For every integer `m >= 4`, the uniform wall `2m / (m - 1)` is strictly less than `3`
--       (and hence strictly less than `4 = |1 - (-1)|^2`), so no nontrivial `1D` unitary character
--       of `Z_m` (`m >= 4`) can assign constant weight `2m / (m - 1)` to all `g != 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.z2_z3_unique_wall_exceeds_3` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L128-L134

theorem BiasedGraphLorentzianWall.z2_z3_unique_wall_exceeds_3 (m : Int) (hm : m ≥ 4) :
    2 * m < 3 * (m - 1) ∧ 2 * m < 4 * (m - 1) := by sorry
