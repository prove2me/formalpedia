-- Prove2me | Theorems.hex_77.hex_27.Thm_BookProof_NsFieldMomentumInverse_isMomInverse_of_memLp
-- name    : BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T07:53:16.208353+00:00
-- url     : https://prove2.me/theorems/772716c2-d025-47cd-83f2-b6e3f78961a6
-- title:
--   `BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp` {m : W} (hm : m ≠ 0) (f : Lp ℂ 2 (volume : Measure W)) (hf : MemLp (fun ξ => (f : W → ℂ) ξ / ((momSymbol m ξ : ℝ) : ℂ)) 2 (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsFieldMomentumInverse`.
--
--   `BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp` {m : W} (hm : m ≠ 0) (f : Lp ℂ 2 (volume : Measure W)) (hf : MemLp (fun ξ => (f : W → ℂ) ξ / ((momSymbol m ξ : ℝ) : ℂ)) 2 (volume : Measure W)) : IsMomInverse m f hf.toLp
--
--   Formalization note: Lean 4 identifier `BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp`.

-- Generated from ChapterNsFieldMomentumInverse.lean — theorem BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Mathlib
import Definitions.hex_30.hex_36.Def_ChapterNsFieldMomentumInverse
open BookProof.NsFieldMomentumInverse



open MeasureTheory SchwartzMap FourierTransform
open BookProof.NsSpatialMultiplier BookProof.FourierMultiplierEsa BookProof.StrichartzWave

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem BookProof.NsFieldMomentumInverse.isMomInverse_of_memLp {m : W} (hm : m ≠ 0) (f : Lp ℂ 2 (volume : Measure W))
    (hf : MemLp (fun ξ => (f : W → ℂ) ξ / ((momSymbol m ξ : ℝ) : ℂ)) 2 (volume : Measure W)) :
    IsMomInverse m f hf.toLp := by sorry
