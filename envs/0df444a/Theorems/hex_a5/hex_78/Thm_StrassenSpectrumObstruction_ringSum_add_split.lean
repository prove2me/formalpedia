-- Prove2me | Theorems.hex_a5.hex_78.Thm_StrassenSpectrumObstruction_ringSum_add_split
-- name    : StrassenSpectrumObstruction.ringSum_add_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:40:24.267991+00:00
-- url     : https://prove2.me/theorems/a578d1e1-e690-5d8c-8c48-a58b48ba147a
-- title:
--   Ring Sum add split (ARR-2026-3777A0KH3T81X8ZP)
-- statement:
--   Formalized theorem `StrassenSpectrumObstruction.ringSum_add_split` from **Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation** (`ARR-2026-3777A0KH3T81X8ZP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L232-L246

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.ringSum_add_split {K : Type} (R : CommRingOps K) (a : Nat) :
    ∀ (b : Nat) (f : Fin (a + b) → K),
      ringSum R (a + b) f =
        R.add (ringSum R a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩))
              (ringSum R b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by sorry
