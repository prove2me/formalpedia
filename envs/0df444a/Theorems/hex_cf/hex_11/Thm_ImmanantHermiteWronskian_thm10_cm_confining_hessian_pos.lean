-- Prove2me | Theorems.hex_cf.hex_11.Thm_ImmanantHermiteWronskian_thm10_cm_confining_hessian_pos
-- name    : ImmanantHermiteWronskian.thm10_cm_confining_hessian_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:09.2741+00:00
-- url     : https://prove2.me/theorems/cf117852-a84f-5088-a424-20397120fcc7
-- title:
--   Thm10 cm confining hessian pos: Quadratic confining Hessian term `m_i * x_i^2 >= 0`, and `> 0` whenever `m_i > 0` and `x_i != 0`
-- statement:
--   Quadratic confining Hessian term `m_i * x_i^2 >= 0`, and `> 0` whenever `m_i > 0` and `x_i != 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm10_cm_confining_hessian_pos` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L171-L187

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm10_cm_confining_hessian_pos (mi : Nat) (xi : Int) (hmi : 0 < mi) (hx : xi ≠ 0) :
    0 < (mi : Int) * (xi * xi) := by sorry
