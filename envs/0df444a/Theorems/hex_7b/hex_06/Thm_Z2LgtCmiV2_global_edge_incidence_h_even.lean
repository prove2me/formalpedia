-- Prove2me | Theorems.hex_7b.hex_06.Thm_Z2LgtCmiV2_global_edge_incidence_h_even
-- name    : Z2LgtCmiV2.global_edge_incidence_h_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:06:47.778587+00:00
-- url     : https://prove2.me/theorems/7b06bb93-e9f4-53c5-aa88-99ebabb5e69d
-- title:
--   Global edge incidence h even (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.global_edge_incidence_h_even` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L120-L124

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.global_edge_incidence_h_even (_nx _ny ex ey : Nat)
    (_hex : ex < _nx) (_hey : ey ≤ _ny) :
    starHitsH ex ey ex ey + starHitsH (ex + 1) ey ex ey = 2 := by sorry
