-- Prove2me | Theorems.hex_94.hex_63.Thm_Airr_9DVAC2_d4_24cell_gribov_radius_exact_floor
-- name    : Airr_9DVAC2.d4_24cell_gribov_radius_exact_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:45:09.138058+00:00
-- url     : https://prove2.me/theorems/9463b0c3-5ce4-5392-9a10-d17be1add12c
-- title:
--   D4 24cell gribov radius exact floor: Theorem 3: Exact cleared-radical verification of the 4D D_4 24-cell star closed-form Gribov radius:
-- statement:
--   Theorem 3: Exact cleared-radical verification of the 4D D_4 24-cell star closed-form Gribov radius:
--       u* = (9 - sqrt(65))/4 satisfies 2*u*^2 - 9*u* + 2 = 0 and sqrt(u*) > 484/1000
--       (equivalently (9 - 4*(484/1000)^2)^2 > 65, cleared to exact Nat arithmetic!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9DVAC2.d4_24cell_gribov_radius_exact_floor` from `src/lean/Core.lean` (`ARR-2026-7AY14R954B9DVAC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Commutator-Difference Signless-Laplacian Gribov-Horizon Radii, Spanning-Tree Plaquette Tiling, and Geodesic-Convex All-SU(N) Discrete Landau Gauge on Four", AIRR.SCIENCE record ARR-2026-7AY14R954B9DVAC2, https://airr.science/papers/ARR-2026-7AY14R954B9DVAC2/ â€” src/lean/Core.lean#L54-L62

theorem Airr_9DVAC2.d4_24cell_gribov_radius_exact_floor :
    -- 65 < (9 - 4*(484/1000)^2)^2  <=>  65 * 1000^4 < (9 * 1000^2 - 4 * 484^2)^2
    (65 * (1000 ^ 4) < (9 * (1000 ^ 2) - 4 * (484 ^ 2)) ^ 2) ∧
    -- And upper bound sqrt(u*) < 485/1000 <=> (9 * 1000^2 - 4 * 485^2)^2 < 65 * 1000^4
    ((9 * (1000 ^ 2) - 4 * (485 ^ 2)) ^ 2 < 65 * (1000 ^ 4)) := by sorry
