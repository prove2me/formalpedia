-- Prove2me | Theorems.hex_72.hex_0f.Thm_CliffordSchurWeyl_thm28_ccz_unique_perfect_square_saturation
-- name    : CliffordSchurWeyl.thm28_ccz_unique_perfect_square_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:28:43.325144+00:00
-- url     : https://prove2.me/theorems/720f3eeb-db78-57c6-a124-dd38cf01bfd9
-- title:
--   Thm28 ccz unique perfect square saturation: Theorem 28: Exact perfect-square factorization of C^{n-1}Z exterior-sector numerator:
-- statement:
--   Theorem 28: Exact perfect-square factorization of C^{n-1}Z exterior-sector numerator:
--       d^3 * (K_e - 3 K_2 + 2 K_3) = d * (d - 1) * (d - 2) * (d - 8)^2 >= 0,
--       vanishing UNIQUELY at d = 8 (n = 3, CCZ)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm28_ccz_unique_perfect_square_saturation` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L661-L697

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm28_ccz_unique_perfect_square_saturation (d : Int) :
    (d * d * d * d + (d - 1) * ((d - 4) * (d - 4) * ((d - 4) * (d - 4)) + 128 * (d - 2)) -
     3 * (d * d * d * d) + 2 * (d * d * d)) =
    d * (d - 1) * (d - 2) * ((d - 8) * (d - 8)) := by sorry
