-- Prove2me | Theorems.hex_a4.hex_1e.Thm_Z2LgtPetzWilsonV2_plaquette_single_flip_energy
-- name    : Z2LgtPetzWilsonV2.plaquette_single_flip_energy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:19:37.824158+00:00
-- url     : https://prove2.me/theorems/a41ec541-64b6-586e-9d6b-c8ae0685207c
-- title:
--   Plaquette single flip energy: T5: Uniform single-plaquette excitation energy Delta E_1 = 4 (gh + gv) across all
-- statement:
--   T5: Uniform single-plaquette excitation energy Delta E_1 = 4 (gh + gv) across all
--       interior and boundary plaquettes on an open ladder.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.plaquette_single_flip_energy` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L64-L69

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.plaquette_single_flip_energy (gh gv : Int) :
    singlePlaquetteFlipEnergy gh gv = 4 * (gh + gv) := by sorry
