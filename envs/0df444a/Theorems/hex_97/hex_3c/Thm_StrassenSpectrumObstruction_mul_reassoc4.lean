-- Prove2me | Theorems.hex_97.hex_3c.Thm_StrassenSpectrumObstruction_mul_reassoc4
-- name    : StrassenSpectrumObstruction.mul_reassoc4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:38:24.970037+00:00
-- url     : https://prove2.me/theorems/973c553f-d28b-559b-8d91-6cc154a3ca65
-- title:
--   Mul reassoc4: ! ### 0. Tiny Constructive Zero-Axiom Integer Ring Helper
-- statement:
--   ! ### 0. Tiny Constructive Zero-Axiom Integer Ring Helper
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.mul_reassoc4` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L29-L30

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.mul_reassoc4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by sorry
