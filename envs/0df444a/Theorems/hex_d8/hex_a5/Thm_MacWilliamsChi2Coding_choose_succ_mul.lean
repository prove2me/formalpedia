-- Prove2me | Theorems.hex_d8.hex_a5.Thm_MacWilliamsChi2Coding_choose_succ_mul
-- name    : MacWilliamsChi2Coding.choose_succ_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:23.65878+00:00
-- url     : https://prove2.me/theorems/d8a5dedb-41bd-58a4-b645-3fdd13a6bf72
-- title:
--   Choose succ mul: Universal Binomial-Choose Absorption Identity:
-- statement:
--   Universal Binomial-Choose Absorption Identity:
--       (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.choose_succ_mul` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L856-L892

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.choose_succ_mul (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by sorry
