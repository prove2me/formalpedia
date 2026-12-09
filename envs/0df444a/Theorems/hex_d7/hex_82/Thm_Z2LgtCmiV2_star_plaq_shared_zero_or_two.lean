-- Prove2me | Theorems.hex_d7.hex_82.Thm_Z2LgtCmiV2_star_plaq_shared_zero_or_two
-- name    : Z2LgtCmiV2.star_plaq_shared_zero_or_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:06:39.25072+00:00
-- url     : https://prove2.me/theorems/d7827687-aa58-5638-819c-cf3901d8f4fc
-- title:
--   Star plaq shared zero or two (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.star_plaq_shared_zero_or_two` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L107-L112

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.star_plaq_shared_zero_or_two (vx vy px py : Nat) :
    starPlaqShared vx vy px py = 0 ∨ starPlaqShared vx vy px py = 2 := by sorry
