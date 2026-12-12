-- Prove2me | Theorems.hex_4b.hex_2d.Thm_Airr_8Q9A9K_cube_lin1
-- name    : Airr_8Q9A9K.cube_lin1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:20:04.314481+00:00
-- url     : https://prove2.me/theorems/4b2d675e-7e07-5386-b19e-61b59d55f51b
-- title:
--   Cube lin1 (ARR-2026-1Y5Y150A8M8Q9A9K)
-- statement:
--   Formalized theorem `Airr_8Q9A9K.cube_lin1` from **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L488-L521

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.cube_lin1 (a b u : Int) :
    (a + b * u) ^ 3 =
    a * a * a + (3 * a * a * b) * u + (3 * a * b * b) * (u * u) + (b * b * b) * (u * u * u) := by sorry
