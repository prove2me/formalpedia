-- Prove2me | Theorems.hex_a8.hex_b9.Thm_MacWilliamsChi2Coding_choose_log_concave
-- name    : MacWilliamsChi2Coding.choose_log_concave
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:47.069176+00:00
-- url     : https://prove2.me/theorems/a8b9d191-db8d-50ee-be3d-7203dab0265b
-- title:
--   Choose log concave: Binomial coefficient log-concavity C(n, j)^2 >= C(n, j-1) * C(n, j+1)
-- statement:
--   Binomial coefficient log-concavity C(n, j)^2 >= C(n, j-1) * C(n, j+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.choose_log_concave` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L924-L962

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.choose_log_concave (n j : Nat) (hj : 1 ≤ j) (hjn : j < n) :
    choose n (j - 1) * choose n (j + 1) ≤ choose n j * choose n j := by sorry
