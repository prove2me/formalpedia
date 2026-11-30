-- Prove2me | Theorems.hex_54.hex_d2.Thm_BookProof_HarmonicOscillator_hasDerivAt_polyGaussC
-- name    : BookProof.HarmonicOscillator.hasDerivAt_polyGaussC
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:58:22.902837+00:00
-- url     : https://prove2.me/theorems/54d2e299-85d6-4674-a5c3-a7ed3a7f36c0
-- title:
--   `BookProof.HarmonicOscillator.hasDerivAt_polyGaussC` (p : Polynomial ℝ) (x : ℝ) : HasDerivAt (polyGaussC p) ((((derivative p - C (1 / 2 : ℝ) * (X * p)).eval x * gaussH x : ℝ) : ℂ))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHarmonicOscillatorEsa`.
--
--   `BookProof.HarmonicOscillator.hasDerivAt_polyGaussC` (p : Polynomial ℝ) (x : ℝ) : HasDerivAt (polyGaussC p) ((((derivative p - C (1 / 2 : ℝ) * (X * p)).eval x * gaussH x : ℝ) : ℂ)) x
--
--   Formalization note: Lean 4 identifier `BookProof.HarmonicOscillator.hasDerivAt_polyGaussC`.

-- Generated from ChapterHarmonicOscillatorEsa.lean — theorem BookProof.HarmonicOscillator.hasDerivAt_polyGaussC
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.HermiteCore
open BookProof.HarmonicOscillator



open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine

theorem BookProof.HarmonicOscillator.hasDerivAt_polyGaussC (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (polyGaussC p)
      ((((derivative p - C (1 / 2 : ℝ) * (X * p)).eval x * gaussH x : ℝ) : ℂ)) x := by sorry
