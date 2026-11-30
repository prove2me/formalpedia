-- Prove2me | Theorems.hex_95.hex_00.Thm_BookProof_ChapterFreeFieldBornSectionBij_bornSection_bornMap
-- name    : BookProof.ChapterFreeFieldBornSectionBij.bornSection_bornMap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T07:14:14.982308+00:00
-- url     : https://prove2.me/theorems/9500c6ca-39dd-4bf0-b440-4c35b15b86ae
-- title:
--   `BookProof.ChapterFreeFieldBornSectionBij.bornSection_bornMap` {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) : bornSection (bornMap x) = x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSectionBij`.
--
--   `BookProof.ChapterFreeFieldBornSectionBij.bornSection_bornMap` {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) : bornSection (bornMap x) = x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSectionBij.bornSection_bornMap`.

-- Generated from ChapterFreeFieldBornSectionBij.lean — theorem BookProof.ChapterFreeFieldBornSectionBij.bornSection_bornMap
import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Mathlib
import Definitions.hex_58.hex_e2.Def_ChapterFreeFieldBornSectionBij
open BookProof.ChapterFreeFieldBornSectionBij

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere
open BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornSurj

theorem BookProof.ChapterFreeFieldBornSectionBij.bornSection_bornMap {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    bornSection (bornMap x) = x := by sorry
