-- Prove2me | Theorems.hex_a7.hex_f6.Thm_StrassenSpectrumObstruction_naive_geom_mean_strict_superadditivity_identity
-- name    : StrassenSpectrumObstruction.naive_geom_mean_strict_superadditivity_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:40:29.851909+00:00
-- url     : https://prove2.me/theorems/a7f64fba-901c-5a1f-a5cc-0209c9b8857b
-- title:
--   Naive geom mean strict superadditivity identity: Theorem 3.1a (Exact 2-mode strict superadditivity of naive geometric mean `w_(1/2, 1/2)`)
-- statement:
--   Theorem 3.1a (Exact 2-mode strict superadditivity of naive geometric mean `w_(1/2, 1/2)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.naive_geom_mean_strict_superadditivity_identity` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L453-L469

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.naive_geom_mean_strict_superadditivity_identity (a1 b1 a2 b2 : Int) :
    ((a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2) ^ 2 - 4 * (a1 * b1) * (a2 * b2) =
      (a1 * b2 - a2 * b1) ^ 2 := by sorry
