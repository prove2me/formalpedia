-- Prove2me | Theorems.hex_6e.hex_f4.Thm_BookProof_HarmonicOscillator_harmonicOsc_not_bounded
-- name    : BookProof.HarmonicOscillator.harmonicOsc_not_bounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:00:00.037388+00:00
-- url     : https://prove2.me/theorems/6ef4528a-2bd1-4a02-bb7e-cbea1aa78351
-- title:
--   `BookProof.HarmonicOscillator.harmonicOsc_not_bounded` : ¬ ∃ C : ℝ, ∀ f : hermiteCore, ‖harmonicOscOp f‖ ≤ C * ‖(f : L2R)‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHarmonicOscillatorEsa`.
--
--   `BookProof.HarmonicOscillator.harmonicOsc_not_bounded` : ¬ ∃ C : ℝ, ∀ f : hermiteCore, ‖harmonicOscOp f‖ ≤ C * ‖(f : L2R)‖
--
--   Formalization note: Lean 4 identifier `BookProof.HarmonicOscillator.harmonicOsc_not_bounded`.

-- Generated from ChapterHarmonicOscillatorEsa.lean — theorem BookProof.HarmonicOscillator.harmonicOsc_not_bounded
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
open BookProof.HarmonicOscillator



open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine

theorem BookProof.HarmonicOscillator.harmonicOsc_not_bounded :
    ¬ ∃ C : ℝ, ∀ f : hermiteCore, ‖harmonicOscOp f‖ ≤ C * ‖(f : L2R)‖ := by sorry
