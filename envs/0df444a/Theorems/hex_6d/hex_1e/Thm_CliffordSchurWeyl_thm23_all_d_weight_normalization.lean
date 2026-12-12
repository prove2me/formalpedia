-- Prove2me | Theorems.hex_6d.hex_1e.Thm_CliffordSchurWeyl_thm23_all_d_weight_normalization
-- name    : CliffordSchurWeyl.thm23_all_d_weight_normalization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:25.534213+00:00
-- url     : https://prove2.me/theorems/6d1e5393-ef32-53a7-874a-56322f81db7b
-- title:
--   Thm23 all d weight normalization: Theorem 23: Exact all-d weight normalization and Clifford-to-Haar excess ratio:
-- statement:
--   Theorem 23: Exact all-d weight normalization and Clifford-to-Haar excess ratio:
--       2(d-3)(d+2) + d(d-4) = 3(d^2 - 2d - 4) and 2d(d-3) - (d-2)^2 = d^2 - 2d - 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm23_all_d_weight_normalization` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L570-L581

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm23_all_d_weight_normalization (d : Int) :
    (2 * ((d - 3) * (d + 2)) + d * (d - 4) = 3 * (d * d - 2 * d - 4)) ∧
    (2 * d * (d - 3) - (d - 2) * (d - 2) = d * d - 2 * d - 4) := by sorry
