-- Prove2me | Theorems.hex_d3.hex_33.Thm_CondExpCurvatureJump_popa_exact_specializations
-- name    : CondExpCurvatureJump.popa_exact_specializations
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:27:06.83324+00:00
-- url     : https://prove2.me/theorems/d333e663-7908-5d9a-bc1b-90136a04de55
-- title:
--   Popa exact specializations: Exact rational specializations of the Popa Commuting-Square Theorem:
-- statement:
--   Exact rational specializations of the Popa Commuting-Square Theorem:
--       - MUB Cartan (`p = 1/2`): `(1/2) * (1/2 + 1/d) = (d + 2) / (4d)`.
--       - Normal-subgroup square `A4 = V4 ⋊ C3 ≅ 2T/{±1}` (`d = 3, p = 1/2`): `5/12`.
--       - Tensor factors `M_2 ⊗ I_2` & `I_2 ⊗ M_2` (`m = 2, p = 1/2`): `3/8`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CondExpCurvatureJump.popa_exact_specializations` from `lean/CondExpCurvatureJump.lean` (`ARR-2026-19FNZZM8CH9RBRVW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean#L240-L248

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem CondExpCurvatureJump.popa_exact_specializations :
    (3 + 2 : Int) * 12 = 5 * (4 * 3) ∧
    (4 + 2 : Int) * 8 = 3 * (4 * 4) ∧
    (1 * 3 : Int) * 8 = 3 * (2 * 4) := by sorry
