-- Prove2me | Theorems.hex_c9.hex_95.Thm_BookProof_ChapterAbelianCyclicCommutant_mem_multModelRep_iff
-- name    : BookProof.ChapterAbelianCyclicCommutant.mem_multModelRep_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T01:49:41.728845+00:00
-- url     : https://prove2.me/theorems/c9959517-ba55-4450-9edb-97739126bd7e
-- title:
--   `BookProof.ChapterAbelianCyclicCommutant.mem_multModelRep_iff` (S : H →L[ℂ] H) : S ∈ multModelRep pi xi hcyc ↔ conjRepSymm pi xi hcyc S ∈ multAlgebra (repMeasure pi xi)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAbelianCyclicCommutant`.
--
--   `BookProof.ChapterAbelianCyclicCommutant.mem_multModelRep_iff` (S : H →L[ℂ] H) : S ∈ multModelRep pi xi hcyc ↔ conjRepSymm pi xi hcyc S ∈ multAlgebra (repMeasure pi xi)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAbelianCyclicCommutant.mem_multModelRep_iff`.

-- Generated from ChapterAbelianCyclicCommutant.lean — theorem BookProof.ChapterAbelianCyclicCommutant.mem_multModelRep_iff
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_6a.hex_a9.Def_ChapterLinftyMaximalAbelian
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_46.hex_0a.Def_ChapterSpectralCommutant
import Definitions.hex_87.hex_f3.Def_ChapterAbelianCyclicModel
import Mathlib
import Definitions.hex_a8.hex_ab.Def_ChapterAbelianCyclicCommutant
open BookProof.ChapterAbelianCyclicCommutant


noncomputable section

open MeasureTheory Complex WeakDual


open BookProof.ChapterLinftyMultiplication BookProof.ChapterLinftyMaximalAbelian
open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralCommutant
open BookProof.ChapterAbelianCyclicModel


variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hcyc : DenseRange (repVec pi xi))

theorem BookProof.ChapterAbelianCyclicCommutant.mem_multModelRep_iff (S : H →L[ℂ] H) :
    S ∈ multModelRep pi xi hcyc ↔
      conjRepSymm pi xi hcyc S ∈ multAlgebra (repMeasure pi xi) := by sorry
