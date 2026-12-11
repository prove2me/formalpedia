-- Prove2me | Theorems.hex_d0.hex_bd.Thm_CondExpCurvatureJump_single_and_mix_decompositions
-- name    : CondExpCurvatureJump.single_and_mix_decompositions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:25:42.902081+00:00
-- url     : https://prove2.me/theorems/d0bdb811-e261-5838-9d6a-ec49f0f40808
-- title:
--   Single and mix decompositions: Equivalent rational-form identity: `κ_single(R) = 1/2 + 1/(1+R)` and
-- statement:
--   Equivalent rational-form identity: `κ_single(R) = 1/2 + 1/(1+R)` and
--       `κ_mix(R) = -1/2 + 1/(1+R)` (cleared denominator `2*(1+R)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.single_and_mix_decompositions` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L44-L48

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.single_and_mix_decompositions (R : Int) :
    (3 + R = (1 + R) + 2) ∧ (1 - R = -(1 + R) + 2) := by sorry
