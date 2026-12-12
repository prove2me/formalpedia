-- Prove2me | Theorems.hex_a5.hex_66.Thm_CliffordSchurWeyl_thm26_all_d_T1_eigenvalue_ordering
-- name    : CliffordSchurWeyl.thm26_all_d_T1_eigenvalue_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:37.870344+00:00
-- url     : https://prove2.me/theorems/a566c855-ec86-50e9-923f-4f7e5781ee6b
-- title:
--   Thm26 all d T1 eigenvalue ordering: Theorem 26: Exact all-n strict ordering for T_1: mu_(1^4)(T1) > 3/4 for all d >= 8
-- statement:
--   Theorem 26: Exact all-n strict ordering for T_1: mu_(1^4)(T1) > 3/4 for all d >= 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm26_all_d_T1_eigenvalue_ordering` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L635-L650

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm26_all_d_T1_eigenvalue_ordering (d : Int) (hd : 8 ≤ d) :
    0 < 12 * (d * d * d) - 76 * (d * d) + 120 * d - 32 := by sorry
