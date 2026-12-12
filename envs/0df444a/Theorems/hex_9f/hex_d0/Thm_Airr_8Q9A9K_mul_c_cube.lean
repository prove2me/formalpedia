-- Prove2me | Theorems.hex_9f.hex_d0.Thm_Airr_8Q9A9K_mul_c_cube
-- name    : Airr_8Q9A9K.mul_c_cube
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:19:47.136095+00:00
-- url     : https://prove2.me/theorems/9fd05691-848a-519c-867d-6bb080ff1312
-- title:
--   Mul c cube (ARR-2026-1Y5Y150A8M8Q9A9K)
-- statement:
--   Formalized theorem `Airr_8Q9A9K.mul_c_cube` from **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L470-L473

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.mul_c_cube (c u : Int) : (c * u) ^ 3 = (c * c * c) * (u * u * u) := by sorry
