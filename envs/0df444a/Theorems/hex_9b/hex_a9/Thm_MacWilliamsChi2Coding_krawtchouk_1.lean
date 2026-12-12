-- Prove2me | Theorems.hex_9b.hex_a9.Thm_MacWilliamsChi2Coding_krawtchouk_1
-- name    : MacWilliamsChi2Coding.krawtchouk_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:17.403551+00:00
-- url     : https://prove2.me/theorems/9ba95c7c-419c-532a-b610-879c331945a0
-- title:
--   Krawtchouk 1 (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.krawtchouk_1` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L602-L614

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.krawtchouk_1 (n q x : Nat) (hx : x ≤ n) :
    krawtchouk n q 1 x = ((q : Int) - 1) * (n : Int) - (q : Int) * (x : Int) := by sorry
