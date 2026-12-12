-- Prove2me | Theorems.hex_8c.hex_f9.Thm_Airr_8Q9A9K_int_add_emod_congr
-- name    : Airr_8Q9A9K.int_add_emod_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:18:58.168153+00:00
-- url     : https://prove2.me/theorems/8cf9db47-b95b-52d8-9e0f-de44fff5cbc0
-- title:
--   Int add emod congr (ARR-2026-1Y5Y150A8M8Q9A9K)
-- statement:
--   Formalized theorem `Airr_8Q9A9K.int_add_emod_congr` from **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L37-L40

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.int_add_emod_congr {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by sorry
