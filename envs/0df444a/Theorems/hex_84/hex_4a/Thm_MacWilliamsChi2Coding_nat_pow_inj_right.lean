-- Prove2me | Theorems.hex_84.hex_4a.Thm_MacWilliamsChi2Coding_nat_pow_inj_right
-- name    : MacWilliamsChi2Coding.nat_pow_inj_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:30:34.556023+00:00
-- url     : https://prove2.me/theorems/844ab5dc-61b9-5f03-b59c-53b5aacb3ed0
-- title:
--   Nat pow inj right: Helper: injectivity of q^a for q >= 2
-- statement:
--   Helper: injectivity of q^a for q >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.nat_pow_inj_right` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L781-L808

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.nat_pow_inj_right (q a b : Nat) (hq : 2 ≤ q) (h : q ^ a = q ^ b) : a = b := by sorry
