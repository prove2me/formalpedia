-- Prove2me | Theorems.hex_6f.hex_c6.Thm_BookProof_MixedLinearEsa_norm_gaugeFun
-- name    : BookProof.MixedLinearEsa.norm_gaugeFun
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T13:06:26.192992+00:00
-- url     : https://prove2.me/theorems/6fc6c391-c3bb-4473-8e58-d8b30572d8bc
-- title:
--   `BookProof.MixedLinearEsa.norm_gaugeFun` (b m : V) (x : V) : ‖gaugeFun b m x‖ = 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterMixedLinearEsa`.
--
--   `BookProof.MixedLinearEsa.norm_gaugeFun` (b m : V) (x : V) : ‖gaugeFun b m x‖ = 1
--
--   Formalization note: Lean 4 identifier `BookProof.MixedLinearEsa.norm_gaugeFun`.

-- Generated from ChapterMixedLinearEsa.lean — theorem BookProof.MixedLinearEsa.norm_gaugeFun
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
open BookProof.MixedLinearEsa



open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem BookProof.MixedLinearEsa.norm_gaugeFun (b m : V) (x : V) : ‖gaugeFun b m x‖ = 1 := by sorry
