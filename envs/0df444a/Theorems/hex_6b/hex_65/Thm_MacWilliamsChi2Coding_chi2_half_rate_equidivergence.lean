-- Prove2me | Theorems.hex_6b.hex_65.Thm_MacWilliamsChi2Coding_chi2_half_rate_equidivergence
-- name    : MacWilliamsChi2Coding.chi2_half_rate_equidivergence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:32:54.213431+00:00
-- url     : https://prove2.me/theorems/6b657f2a-9aa5-50ba-9c82-7db08c5470bf
-- title:
--   Chi2 half rate equidivergence: Theorem 4.1(c) (Half-Rate Equidivergence Law):
-- statement:
--   Theorem 4.1(c) (Half-Rate Equidivergence Law):
--       Equal chi^2(C) = chi^2(C^perp) holds iff 2*k = n (for EVERY half-rate code,
--       not merely self-dual codes!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.chi2_half_rate_equidivergence` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L810-L825

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.chi2_half_rate_equidivergence (q n k XC XCp : Nat)
    (hq : 2 ≤ q) (hpos : 0 < XCp)
    (hratio : XC * q ^ (2 * k) = XCp * q ^ n) :
    XC = XCp ↔ 2 * k = n := by sorry
