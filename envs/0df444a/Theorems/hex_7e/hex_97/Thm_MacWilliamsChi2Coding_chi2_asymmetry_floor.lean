-- Prove2me | Theorems.hex_7e.hex_97.Thm_MacWilliamsChi2Coding_chi2_asymmetry_floor
-- name    : MacWilliamsChi2Coding.chi2_asymmetry_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:30:40.243965+00:00
-- url     : https://prove2.me/theorems/7e97ecf7-b7ea-5cab-9ff5-b455e72f1db0
-- title:
--   Chi2 asymmetry floor: Theorem 4.1(c) (Universal chi^2 Dual-Asymmetry Floor):
-- statement:
--   Theorem 4.1(c) (Universal chi^2 Dual-Asymmetry Floor):
--       max(1 + chi^2(C), 1 + chi^2(C^perp)) >= q^|n - 2k|.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.chi2_asymmetry_floor` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L827-L854

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.chi2_asymmetry_floor (q n k D XC XCp : Nat)
    (hq : 2 ≤ q) (hC : D ≤ XC) (hCp : D ≤ XCp)
    (hratio : XC * q ^ (2 * k) = XCp * q ^ n) :
    (n ≥ 2 * k → D * q ^ (n - 2 * k) ≤ XC) ∧
    (2 * k ≥ n → D * q ^ (2 * k - n) ≤ XCp) := by sorry
