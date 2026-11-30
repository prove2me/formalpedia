-- Prove2me | Theorems.hex_a1.hex_da.Thm_BookProof_ChapterPvmFibreInducedSystem_isHilbertSum_homEmb
-- name    : BookProof.ChapterPvmFibreInducedSystem.isHilbertSum_homEmb
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T20:50:05.085662+00:00
-- url     : https://prove2.me/theorems/a1da4ce8-cfd3-43de-a023-69303ff64f75
-- title:
--   `BookProof.ChapterPvmFibreInducedSystem.isHilbertSum_homEmb` (hS : OrthCyclicFamily P S) (hdense : Dense ((Submodule.span ℂ (familyOrbit P S) : Submodule ℂ H) : Set H)) (hmu : ∀ ψ
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPvmFibreInducedSystem`.
--
--   `BookProof.ChapterPvmFibreInducedSystem.isHilbertSum_homEmb` (hS : OrthCyclicFamily P S) (hdense : Dense ((Submodule.span ℂ (familyOrbit P S) : Submodule ℂ H) : Set H)) (hmu : ∀ ψ : S, pvmMeasure P (ψ : H) = μ) : IsHilbertSum ℂ (fun _ : S => Lp ℂ 2 μ) (homEmb hmu)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterPvmFibreInducedSystem.isHilbertSum_homEmb`.

-- Generated from ChapterPvmFibreInducedSystem.lean — theorem BookProof.ChapterPvmFibreInducedSystem.isHilbertSum_homEmb
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
import Definitions.hex_a4.hex_4c.Def_ChapterPvmCyclicUnitary
import Definitions.hex_ce.hex_d6.Def_ChapterPvmCyclicDecomposition
import Definitions.hex_8a.hex_df.Def_ChapterPvmInducedSystem
import Definitions.hex_64.hex_10.Def_ChapterMackeyQuasiInvariant
import Definitions.hex_79.hex_b1.Def_ChapterL2FibreSum
import Definitions.hex_c6.hex_94.Def_ChapterHilbertSumIntertwine
import Mathlib
import Definitions.hex_d7.hex_74.Def_ChapterPvmFibreInducedSystem
open BookProof.ChapterPvmFibreInducedSystem


open MeasureTheory
open scoped InnerProductSpace


open BookProof.ChapterPvmMeasure BookProof.ChapterPvmCyclicUnitary
open BookProof.ChapterPvmCyclicDecomposition BookProof.ChapterPvmInducedSystem
open BookProof.ChapterMackeyQuasiInvariant BookProof.ChapterL2FibreSum
open BookProof.ChapterHilbertSumIntertwine

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {P : Pvm X H} {S : Set H} {μ : Measure X}

theorem BookProof.ChapterPvmFibreInducedSystem.isHilbertSum_homEmb (hS : OrthCyclicFamily P S)
    (hdense : Dense ((Submodule.span ℂ (familyOrbit P S) : Submodule ℂ H) : Set H))
    (hmu : ∀ ψ : S, pvmMeasure P (ψ : H) = μ) :
    IsHilbertSum ℂ (fun _ : S => Lp ℂ 2 μ) (homEmb hmu) := by sorry
