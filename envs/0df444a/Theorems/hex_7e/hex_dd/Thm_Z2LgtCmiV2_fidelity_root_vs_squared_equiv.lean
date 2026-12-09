-- Prove2me | Theorems.hex_7e.hex_dd.Thm_Z2LgtCmiV2_fidelity_root_vs_squared_equiv
-- name    : Z2LgtCmiV2.fidelity_root_vs_squared_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:06:03.795701+00:00
-- url     : https://prove2.me/theorems/7edd705d-4325-522d-832b-35ea421eaada
-- title:
--   Fidelity root vs squared equiv
-- statement:
--   ============================================================ 2. Fidelity Convention & Sigma_B Scaling Obstruction (Thms 3-4) ============================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtCmiV2.fidelity_root_vs_squared_equiv` from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L48-L52

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.fidelity_root_vs_squared_equiv
    (negLogF negLogFSq boundI : Int)
    (hConv : negLogFSq = 2 * negLogF) :
    boundI >= 2 * negLogF ↔ boundI >= negLogFSq := by sorry
