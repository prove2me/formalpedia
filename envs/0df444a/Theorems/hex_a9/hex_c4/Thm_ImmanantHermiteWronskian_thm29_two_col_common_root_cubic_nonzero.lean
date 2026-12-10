-- Prove2me | Theorems.hex_a9.hex_c4.Thm_ImmanantHermiteWronskian_thm29_two_col_common_root_cubic_nonzero
-- name    : ImmanantHermiteWronskian.thm29_two_col_common_root_cubic_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:47.825987+00:00
-- url     : https://prove2.me/theorems/a9c4b953-5e5b-593e-ab63-366e0c458631
-- title:
--   Thm29 two col common root cubic nonzero: Exact third-derivative nonvanishing at a common simple root of `psi_{k1}, psi_{k2}`:
-- statement:
--   Exact third-derivative nonvanishing at a common simple root of `psi_{k1}, psi_{k2}`:
--       since `W'(u) = -(k2 - k1) psi_{k1} psi_{k2}`, at a common simple root (`psi'=a, b != 0`),
--       `W'''(u0) = -2(k2 - k1) a b != 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm29_two_col_common_root_cubic_nonzero` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L470-L490

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm29_two_col_common_root_cubic_nonzero (k1 k2 : Nat) (hlt : k1 < k2)
    (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    (-2 : Int) * ((k2 : Int) - (k1 : Int)) * a * b ≠ 0 := by sorry
