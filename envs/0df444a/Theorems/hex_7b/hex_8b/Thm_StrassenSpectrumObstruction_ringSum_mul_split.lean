-- Prove2me | Theorems.hex_7b.hex_8b.Thm_StrassenSpectrumObstruction_ringSum_mul_split
-- name    : StrassenSpectrumObstruction.ringSum_mul_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:41:00.298259+00:00
-- url     : https://prove2.me/theorems/7b8b6faf-95f6-5b79-8505-6bc696a5b50f
-- title:
--   Ring Sum mul split (ARR-2026-3777A0KH3T81X8ZP)
-- statement:
--   Formalized theorem `StrassenSpectrumObstruction.ringSum_mul_split` from **Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation** (`ARR-2026-3777A0KH3T81X8ZP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L262-L305

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.ringSum_mul_split {K : Type} (R : CommRingOps K) (b : Nat) (hb : 0 < b) :
    ∀ (a : Nat) (f : Fin a → K) (g : Fin b → K),
      R.mul (ringSum R a f) (ringSum R b g) =
        ringSum R (a * b) (fun idx =>
          R.mul (f ⟨idx.val / b, div_lt_of_lt_mul_right idx.isLt⟩)
                (g ⟨idx.val % b, Nat.mod_lt _ hb⟩)) := by sorry
