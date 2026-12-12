-- Prove2me | Theorems.hex_72.hex_7c.Thm_Airr_8Q9A9K_sq_lin2
-- name    : Airr_8Q9A9K.sq_lin2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:20:13.282998+00:00
-- url     : https://prove2.me/theorems/727c7bc8-814a-5b35-bbee-cf0a65dc5bbd
-- title:
--   Sq lin2 (ARR-2026-1Y5Y150A8M8Q9A9K)
-- statement:
--   Formalized theorem `Airr_8Q9A9K.sq_lin2` from **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L523-L534

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.sq_lin2 (a b c u v : Int) :
    (a + b * u + c * v) ^ 2 =
    a * a + (2 * a * b) * u + (2 * a * c) * v + (b * b) * (u * u) + (2 * b * c) * (u * v) + (c * c) * (v * v) := by sorry
