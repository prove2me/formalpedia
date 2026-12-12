-- Prove2me | Theorems.hex_73.hex_99.Thm_Airr_8Q9A9K_famV_div64
-- name    : Airr_8Q9A9K.famV_div64
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:20:45.967216+00:00
-- url     : https://prove2.me/theorems/7399d58e-1e45-5af1-8014-dacad152ee78
-- title:
--   Fam V div64 (ARR-2026-1Y5Y150A8M8Q9A9K)
-- statement:
--   Formalized theorem `Airr_8Q9A9K.famV_div64` from **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L684-L700

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.famV_div64 (x y z64 : Int) (hy_odd : y % 2 = 1)
    (heq64 : x ^ 3 + y ^ 4 = 64 * z64) : (3 * x + 2 * y ^ 2 + 1) % 64 = 0 := by sorry
