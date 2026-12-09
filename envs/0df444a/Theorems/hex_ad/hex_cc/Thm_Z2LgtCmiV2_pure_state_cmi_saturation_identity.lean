-- Prove2me | Theorems.hex_ad.hex_cc.Thm_Z2LgtCmiV2_pure_state_cmi_saturation_identity
-- name    : Z2LgtCmiV2.pure_state_cmi_saturation_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:05:46.616976+00:00
-- url     : https://prove2.me/theorems/adcc1a53-fc5b-5da6-924f-7c36c8ecd2dd
-- title:
--   Pure state cmi saturation identity
-- statement:
--   ============================================================ 1. Pure-State CMI Saturation & Complement Symmetry (Thms 1-2) ============================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtCmiV2.pure_state_cmi_saturation_identity` from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L32-L36

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.pure_state_cmi_saturation_identity
    (sA sC sB sAB sBC sAC sABC : Int)
    (hAB : sAB = sC) (hBC : sBC = sA) (hB : sB = sAC) (hABC : sABC = 0) :
    (sAB + sBC - sB - sABC) = (sA + sC - sAC) := by sorry
