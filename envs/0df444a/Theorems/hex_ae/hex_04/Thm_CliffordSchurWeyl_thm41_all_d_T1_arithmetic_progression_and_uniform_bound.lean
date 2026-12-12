-- Prove2me | Theorems.hex_ae.hex_04.Thm_CliffordSchurWeyl_thm41_all_d_T1_arithmetic_progression_and_uniform_bound
-- name    : CliffordSchurWeyl.thm41_all_d_T1_arithmetic_progression_and_uniform_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:29:30.574655+00:00
-- url     : https://prove2.me/theorems/ae045d41-e572-58de-9892-8415ef9d782f
-- title:
--   Thm41 all d T1 arithmetic progression and uniform bound: Theorem 41: Exact all-n T_1 arithmetic progression mu_lambda(T_1) = (3d^2 + 3*sigma*d - 4)/(4(d^2-1))
-- statement:
--   Theorem 41: Exact all-n T_1 arithmetic progression mu_lambda(T_1) = (3d^2 + 3*sigma*d - 4)/(4(d^2-1))
--       (sigma in {-1, 0, +1}), strict ordering mu_(4) < mu_(2,2) < mu_(1^4), and uniform bound
--       mu_(1^4)(T_1) <= 53/63 for all d >= 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm41_all_d_T1_arithmetic_progression_and_uniform_bound` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L1180-L1252

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm41_all_d_T1_arithmetic_progression_and_uniform_bound (d : Int) (hd : 8 ≤ d) :
    (d * d * (d + 3) * (3 * d + 6) - 16 * (d + 1) * (d + 2) =
     (d + 2) * (d + 4) * (3 * (d * d) - 3 * d - 4)) ∧
    (3 * (d * d * d * d) - 16 * (d * d - 1) = (d * d - 4) * (3 * (d * d) - 4)) ∧
    (d * d * (d - 3) * (3 * d - 6) - 16 * (d - 1) * (d - 2) =
     (d - 4) * (d - 2) * (3 * (d * d) + 3 * d - 4)) ∧
    (63 * (3 * (d * d) + 3 * d - 4) ≤ 53 * (4 * (d * d - 1))) := by sorry
