-- Prove2me | Theorems.hex_76.hex_cb.Thm_Airr_8Q9A9K_int_pow_emod
-- name    : Airr_8Q9A9K.int_pow_emod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:19:40.728496+00:00
-- url     : https://prove2.me/theorems/76cb6ba4-2cda-54b0-afe2-7c36b182c37c
-- title:
--   Int pow emod (ARR-2026-1Y5Y150A8M8Q9A9K)
-- statement:
--   Formalized theorem `Airr_8Q9A9K.int_pow_emod` from **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L47-L53

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.int_pow_emod (x : Int) (n : Nat) (m : Int) :
    (x ^ n) % m = ((x % m) ^ n) % m := by sorry
