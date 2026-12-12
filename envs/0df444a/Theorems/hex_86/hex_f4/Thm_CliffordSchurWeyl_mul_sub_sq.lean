-- Prove2me | Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq
-- name    : CliffordSchurWeyl.mul_sub_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:25:58.648865+00:00
-- url     : https://prove2.me/theorems/86f43427-ed32-5b01-901d-842343f8b529
-- title:
--   Mul sub sq (ARR-2026-5SAHXW64Q899ETTD)
-- statement:
--   Formalized theorem `CliffordSchurWeyl.mul_sub_sq` from **Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Universal Gowers-U^3 Diagonal No-Go Law** (`ARR-2026-5SAHXW64Q899ETTD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L24-L29

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.mul_sub_sq (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by sorry
