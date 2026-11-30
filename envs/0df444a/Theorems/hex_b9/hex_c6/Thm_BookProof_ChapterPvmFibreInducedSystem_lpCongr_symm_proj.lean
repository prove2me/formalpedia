-- Prove2me | Theorems.hex_b9.hex_c6.Thm_BookProof_ChapterPvmFibreInducedSystem_lpCongr_symm_proj
-- name    : BookProof.ChapterPvmFibreInducedSystem.lpCongr_symm_proj
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T20:50:00.979723+00:00
-- url     : https://prove2.me/theorems/b9c615fe-f4f2-46fb-bfd4-12983f521fbd
-- title:
--   `BookProof.ChapterPvmFibreInducedSystem.lpCongr_symm_proj` {μ ν : Measure X} (h : μ = ν) {E : Set X} (hE : MeasurableSet E) (f : Lp ℂ 2 ν) : (lpCongr h).symm (proj ν hE f) = proj μ
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPvmFibreInducedSystem`.
--
--   `BookProof.ChapterPvmFibreInducedSystem.lpCongr_symm_proj` {μ ν : Measure X} (h : μ = ν) {E : Set X} (hE : MeasurableSet E) (f : Lp ℂ 2 ν) : (lpCongr h).symm (proj ν hE f) = proj μ hE ((lpCongr h).symm f)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterPvmFibreInducedSystem.lpCongr_symm_proj`.

-- Generated from ChapterPvmFibreInducedSystem.lean — theorem BookProof.ChapterPvmFibreInducedSystem.lpCongr_symm_proj
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
import Definitions.hex_a4.hex_4c.Def_ChapterPvmCyclicUnitary
import Definitions.hex_ce.hex_d6.Def_ChapterPvmCyclicDecomposition
import Definitions.hex_8a.hex_df.Def_ChapterPvmInducedSystem
import Definitions.hex_64.hex_10.Def_ChapterMackeyQuasiInvariant
import Definitions.hex_79.hex_b1.Def_ChapterL2FibreSum
import Definitions.hex_c6.hex_94.Def_ChapterHilbertSumIntertwine
import Mathlib
import Definitions.hex_d7.hex_74.Def_ChapterPvmFibreInducedSystem
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
open BookProof.ChapterElectroweakFieldStrength
open BookProof.ChapterPvmFibreInducedSystem


open MeasureTheory
open scoped InnerProductSpace


open BookProof.ChapterPvmMeasure BookProof.ChapterPvmCyclicUnitary
open BookProof.ChapterPvmCyclicDecomposition BookProof.ChapterPvmInducedSystem
open BookProof.ChapterMackeyQuasiInvariant BookProof.ChapterL2FibreSum
open BookProof.ChapterHilbertSumIntertwine

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem BookProof.ChapterPvmFibreInducedSystem.lpCongr_symm_proj {μ ν : Measure X} (h : μ = ν) {E : Set X} (hE : MeasurableSet E)
    (f : Lp ℂ 2 ν) :
    (lpCongr h).symm (proj ν hE f) = proj μ hE ((lpCongr h).symm f) := by sorry
