-- Prove2me | Theorems.hex_b3.hex_c2.Thm_BiasedGraphLorentzianWall_h22_z3_isolated_rs_identity
-- name    : BiasedGraphLorentzianWall.h22_z3_isolated_rs_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:35.350822+00:00
-- url     : https://prove2.me/theorems/b3c2e925-404c-588b-8f38-d323e0fce2d0
-- title:
--   H22 z3 isolated rs identity: Theorem 4.1(b) (`Z_3`-gain `H_{2,2}^{Z_3}` isolated-point Real Stability at `alpha = 3`):
-- statement:
--   Theorem 4.1(b) (`Z_3`-gain `H_{2,2}^{Z_3}` isolated-point Real Stability at `alpha = 3`):
--       Along `x(v) = (1, v, 1, v, 1, 1, 1, 1)`, `Delta_{4,7} P(x(v); alpha) = 8*alpha^2*v^3*(3 - alpha + 2*v)`.
--       Substituting `v = (alpha - 3) / 4` (cleared by multiplying by `4^4 = 256`) gives the exact
--       polynomial identity `8 * a^2 * (a - 3)^3 * (4*(3 - a) + 2*(a - 3)) = -16 * a^2 * (3 - a)^4`,
--       which is strictly negative for EVERY `alpha != 3` (`alpha > 0`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.h22_z3_isolated_rs_identity` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L155-L163

theorem BiasedGraphLorentzianWall.h22_z3_isolated_rs_identity (a d : Int) :
    8 * a * a * (a - 3 * d) * (a - 3 * d) * (a - 3 * d) * (4 * (3 * d - a) + 2 * (a - 3 * d))
    = -(16 * a * a * (3 * d - a) * (3 * d - a) * (3 * d - a) * (3 * d - a)) := by sorry
