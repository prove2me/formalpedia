-- Prove2me | Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
-- name    : CliffordSchurWeyl.mul_cp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:26:21.066427+00:00
-- url     : https://prove2.me/theorems/b2f8b665-3205-5cfc-baab-784ace2462e5
-- title:
--   Mul cp (ARR-2026-5SAHXW64Q899ETTD)
-- statement:
--   Formalized theorem `CliffordSchurWeyl.mul_cp` from **Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Universal Gowers-U^3 Diagonal No-Go Law** (`ARR-2026-5SAHXW64Q899ETTD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L38-L38

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.mul_cp (a b x y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by sorry
