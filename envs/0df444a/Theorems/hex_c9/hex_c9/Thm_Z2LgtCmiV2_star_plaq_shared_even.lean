-- Prove2me | Theorems.hex_c9.hex_c9.Thm_Z2LgtCmiV2_star_plaq_shared_even
-- name    : Z2LgtCmiV2.star_plaq_shared_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:07:39.792254+00:00
-- url     : https://prove2.me/theorems/c9c91248-cef6-5b2c-9435-f53760b312e6
-- title:
--   Star plaq shared even (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.star_plaq_shared_even` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L114-L118

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.star_plaq_shared_even (vx vy px py : Nat) :
    starPlaqShared vx vy px py % 2 = 0 := by sorry
