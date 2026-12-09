-- Prove2me | Theorems.hex_70.hex_7b.Thm_Z2LgtCmiV2_nonmonotone_crossover_witness
-- name    : Z2LgtCmiV2.nonmonotone_crossover_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:07:10.825271+00:00
-- url     : https://prove2.me/theorems/707bde21-a7ec-5635-8a7c-e8f6d249b88e
-- title:
--   Nonmonotone crossover witness (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.nonmonotone_crossover_witness` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L144-L150

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.nonmonotone_crossover_witness
    (g1 g2 g3 d1 d2 d3 s1 s2 s3 : Int)
    (_hg12 : g1 < g2) (_hg23 : g2 < g3)
    (hs12 : s1 < s2) (hs23 : s2 < s3)
    (hd12 : d1 > d2) (_hd23 : d2 < d3) :
    ¬ (d1 ≤ d2 ∧ d2 ≤ d3) ∧ (s1 < s2 ∧ s2 < s3) := by sorry
