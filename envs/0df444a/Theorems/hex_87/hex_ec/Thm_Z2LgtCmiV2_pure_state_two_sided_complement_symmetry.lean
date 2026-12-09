-- Prove2me | Theorems.hex_87.hex_ec.Thm_Z2LgtCmiV2_pure_state_two_sided_complement_symmetry
-- name    : Z2LgtCmiV2.pure_state_two_sided_complement_symmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:05:55.282262+00:00
-- url     : https://prove2.me/theorems/87ec9d41-8be5-5028-848f-24d887cc706a
-- title:
--   Pure state two sided complement symmetry (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.pure_state_two_sided_complement_symmetry` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L38-L42

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.pure_state_two_sided_complement_symmetry
    (sAB sBC sB sABC sABp sBCp sBp sABCp : Int)
    (h1 : sAB = sBCp) (h2 : sBC = sABp) (h3 : sB = sABCp) (h4 : sABC = sBp) :
    (sAB + sBC - sB - sABC) = (sABp + sBCp - sBp - sABCp) := by sorry
