-- Prove2me | Theorems.hex_61.hex_ad.Thm_StrassenSpectrumObstruction_v1_counterexamples_exact_witnesses
-- name    : StrassenSpectrumObstruction.v1_counterexamples_exact_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:39:40.856305+00:00
-- url     : https://prove2.me/theorems/61ad1925-aa8b-56cc-8207-e6d8d1818aef
-- title:
--   V1 counterexamples exact witnesses: Theorem 3.1c (Explicit repair of v1's two superadditivity counterexamples)
-- statement:
--   Theorem 3.1c (Explicit repair of v1's two superadditivity counterexamples).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.v1_counterexamples_exact_witnesses` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L511-L514

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.v1_counterexamples_exact_witnesses :
    (3 : Int) ^ 2 > 8 ∧ (20 - 10 : Int) ^ 2 > 16 * 6 := by sorry
