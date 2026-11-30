-- Prove2me | Theorems.hex_ce.hex_bc.Thm_BookProof_ChapterAbelianCyclicCommutant_commutant_repSet_isCommutative_inc
-- name    : BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T18:44:39.729382+00:00
-- url     : https://prove2.me/theorems/cebc064b-886f-4d38-ad71-05d823028a18
-- title:
--   `BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc` {S R : H →L[ℂ] H} (hS : S ∈ (repSet pi).centralizer) (hR : R ∈ (repSet pi).centralizer) : S * R = R * S
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAbelianCyclicCommutant`.
--
--   `BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc` {S R : H →L[ℂ] H} (hS : S ∈ (repSet pi).centralizer) (hR : R ∈ (repSet pi).centralizer) : S * R = R * S
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc`.
--
--   Replaces the retired node `BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative`, whose stored statement omitted the `hcyc` hypothesis binder (dropped `include`).

-- Generated from ChapterAbelianCyclicCommutant.lean — theorem BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc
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


include hcyc in

theorem BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc {S R : H →L[ℂ] H}
    (hS : S ∈ (repSet pi).centralizer) (hR : R ∈ (repSet pi).centralizer) :
    S * R = R * S := by sorry
