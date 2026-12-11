-- Prove2me | Theorems.hex_a7.hex_ec.Thm_CondExpCurvatureJump_finite_theta_cayley_be_negative
-- name    : CondExpCurvatureJump.finite_theta_cayley_be_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:27:24.207222+00:00
-- url     : https://prove2.me/theorems/a7ec13ee-5c9f-503d-af61-67c749c94776
-- title:
--   Finite theta cayley be negative: Exact finite-`θ` Cayley-rational Bakry-Émery witness (`d = 3`, `t = 1/20` and `t = 1/10`):
-- statement:
--   Exact finite-`θ` Cayley-rational Bakry-Émery witness (`d = 3`, `t = 1/20` and `t = 1/10`):
--       - At `t = 1/20`: exact ratio `-12865 / 80802 < -3 / 20` (strictly below `-0.15`).
--       - At `t = 1/10`: exact ratio `-715 / 5202 < -1 / 8` (strictly below `-0.125`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.finite_theta_cayley_be_negative` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L281-L287

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.finite_theta_cayley_be_negative :
    (-12865 : Int) * 20 < (-3) * 80802 ∧
    (-715 : Int) * 8 < (-1) * 5202 := by sorry
