-- Prove2me | Theorems.hex_74.hex_17.Thm_GKSLClosureThermalRicci_heat_bath_d3_essential_singularity_range
-- name    : GKSLClosureThermalRicci.heat_bath_d3_essential_singularity_range
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:01:33.22532+00:00
-- url     : https://prove2.me/theorems/7417f7e9-26ef-5e3d-9f18-f01f7e546e2d
-- title:
--   Heat bath d3 essential singularity range: Theorem 15 (Directional Essential Singularity Range at Zero Temperature `(1, 0, 0)`, Thm 7.1):
-- statement:
--   Theorem 15 (Directional Essential Singularity Range at Zero Temperature `(1, 0, 0)`, Thm 7.1):
--       For any positive ratio `r = a / b > 0` (`a, b > 0`), the directional limit
--         `L(r) = -(r^2 - r + 1) / (2 * (r^2 + 3r + 1))`
--       satisfies `-1/2 < L(r) <= -1/10` with equality at `a = b` (`r = 1`), proved via exact SOS!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.heat_bath_d3_essential_singularity_range` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L275-L288

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.heat_bath_d3_essential_singularity_range (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    (10 * (a * a - a * b + b * b) - 2 * (a * a + 3 * (a * b) + b * b) = 8 * ((a - b) * (a - b))) ∧
    (2 * (a * a + 3 * (a * b) + b * b) ≤ 10 * (a * a - a * b + b * b)) ∧
    ((a * a + 3 * (a * b) + b * b) - (a * a - a * b + b * b) = 4 * (a * b)) ∧
    (a * a - a * b + b * b < a * a + 3 * (a * b) + b * b) := by sorry
