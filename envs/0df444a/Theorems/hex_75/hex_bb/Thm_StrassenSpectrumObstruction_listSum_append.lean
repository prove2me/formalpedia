-- Prove2me | Theorems.hex_75.hex_bb.Thm_StrassenSpectrumObstruction_listSum_append
-- name    : StrassenSpectrumObstruction.listSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:38:36.592024+00:00
-- url     : https://prove2.me/theorems/75bb45a1-2088-5d95-8a4e-739f9c841c1b
-- title:
--   List Sum append (ARR-2026-3777A0KH3T81X8ZP)
-- statement:
--   Formalized theorem `StrassenSpectrumObstruction.listSum_append` from **Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation** (`ARR-2026-3777A0KH3T81X8ZP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L59-L64

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.listSum_append {S : Type} (R : StrassenSemiring S) :
    ∀ (xs ys : List S), listSum R (xs ++ ys) = R.add (listSum R xs) (listSum R ys) := by sorry
