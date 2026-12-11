-- Prove2me | Theorems.hex_da.hex_32.Thm_CondExpCurvatureJump_variance_splitting_int
-- name    : CondExpCurvatureJump.variance_splitting_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:25:14.22359+00:00
-- url     : https://prove2.me/theorems/da325eae-beec-5d35-93bb-6751f1266d83
-- title:
--   Variance splitting int: Exact cleared-denominator variance-splitting identity for convex weights
-- statement:
--   Exact cleared-denominator variance-splitting identity for convex weights
--       `p + q = s` (setting `s = 1` recovers `p A^2 + q B^2 = (p A + q B)^2 + p q (A - B)^2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.variance_splitting_int` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L18-L24

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.variance_splitting_int (p q s A B : Int) (hs : p + q = s) :
    s * (p * (A * A) + q * (B * B)) =
      (p * A + q * B) * (p * A + q * B) + p * q * ((A - B) * (A - B)) := by sorry
