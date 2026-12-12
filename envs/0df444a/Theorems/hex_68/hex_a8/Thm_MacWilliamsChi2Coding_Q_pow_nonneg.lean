-- Prove2me | Theorems.hex_68.hex_a8.Thm_MacWilliamsChi2Coding_Q_pow_nonneg
-- name    : MacWilliamsChi2Coding.Q.pow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:31:32.820348+00:00
-- url     : https://prove2.me/theorems/68a843f0-b3e0-527d-a536-c9f160c323cc
-- title:
--   Pow nonneg (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.Q.pow_nonneg` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1095-L1105

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.Q.pow_nonneg {x : Q} (hx : Q.le (Q.ofNat 0) x) (k : Nat) :
    Q.le (Q.ofNat 0) (Q.pow x k) := by sorry
