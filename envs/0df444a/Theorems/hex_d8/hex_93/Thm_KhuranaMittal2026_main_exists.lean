-- Prove2me | Theorems.hex_d8.hex_93.Thm_KhuranaMittal2026_main_exists
-- name    : KhuranaMittal2026.main_exists
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:29:22.040712+00:00
-- url     : https://prove2.me/theorems/d89352cf-60be-5a4e-93fa-981fb01231f1
-- title:
--   Main result: there is a non-commutative unit-central ring with stable range one
-- statement:
--   There is a ring R (in Type) whose units are all central, which has stable range one, and which has elements a, b with ab ≠ ba. This answers Question 3.4 of Khurana, Marks and Srivastava (2010) in the negative.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Abstract and Theorem 2.4

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem main_exists : ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧
    ∃ a b : R, a * b ≠ b * a := by
  sorry

end KhuranaMittal2026
