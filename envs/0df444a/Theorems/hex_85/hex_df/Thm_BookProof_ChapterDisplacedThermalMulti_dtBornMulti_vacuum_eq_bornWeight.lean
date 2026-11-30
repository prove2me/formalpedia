-- Prove2me | Theorems.hex_85.hex_df.Thm_BookProof_ChapterDisplacedThermalMulti_dtBornMulti_vacuum_eq_bornWeight
-- name    : BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T23:02:22.329859+00:00
-- url     : https://prove2.me/theorems/85dfebbe-d83a-4e91-aa7c-c334f809a18c
-- title:
--   `BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight` (q : EuclideanSpace ℝ (Fin n)) (k : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) : dtBornMulti 0 (Real.sq
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDisplacedThermalMulti`.
--
--   `BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight` (q : EuclideanSpace ℝ (Fin n)) (k : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) : dtBornMulti 0 (Real.sqrt 2 • q) (fun l => Real.sqrt 2 • k l) j = BookProof.ChapterSoftmaxBorn.bornWeight q k j
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight`.

-- Generated from ChapterDisplacedThermalMulti.lean — theorem BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight
import Mathlib
import Definitions.hex_05.hex_61.Def_ChapterDisplacedThermalMulti
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Definitions.hex_63.hex_fc.Def_ChapterSoftmaxBorn
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterDisplacedThermalOverlap
open BookProof.ChapterSoftmaxBorn
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterDisplacedThermalMulti


noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal


open BookProof.ChapterDisplacedThermalOverlap

variable {n m : ℕ}

theorem BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight (q : EuclideanSpace ℝ (Fin n))
    (k : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    dtBornMulti 0 (Real.sqrt 2 • q) (fun l => Real.sqrt 2 • k l) j
      = BookProof.ChapterSoftmaxBorn.bornWeight q k j := by sorry
