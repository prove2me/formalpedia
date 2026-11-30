-- Prove2me | Theorems.hex_82.hex_be.Thm_BookProof_ChapterWignerOrbitClassification_hermOfMom_spaceRefMom
-- name    : BookProof.ChapterWignerOrbitClassification.hermOfMom_spaceRefMom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T18:14:39.65599+00:00
-- url     : https://prove2.me/theorems/82be4c4e-d35a-4429-9a3c-b056278ad372
-- title:
--   `BookProof.ChapterWignerOrbitClassification.hermOfMom_spaceRefMom` (m : ℝ) : hermOfMom (spaceRefMom m) = !![(m : ℂ), 0; 0, -(m : ℂ)]
-- statement:
--   Prove the following Lean 4 theorem from `ChapterWignerOrbitClassification`.
--
--   `BookProof.ChapterWignerOrbitClassification.hermOfMom_spaceRefMom` (m : ℝ) : hermOfMom (spaceRefMom m) = !![(m : ℂ), 0; 0, -(m : ℂ)]
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterWignerOrbitClassification.hermOfMom_spaceRefMom`.

-- Generated from ChapterWignerOrbitClassification.lean — theorem BookProof.ChapterWignerOrbitClassification.hermOfMom_spaceRefMom
import Definitions.hex_41.hex_20.Def_ChapterWignerLittleGroupOrbits
import Mathlib
import Definitions.hex_35.hex_54.Def_ChapterWignerOrbitClassification
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
open BookProof.ChapterWignerLittleGroup
open BookProof.ChapterWignerOrbitClassification


open Matrix Complex


open BookProof.ChapterWignerLittleGroup BookProof.ChapterWignerLittleGroupOrbits

theorem BookProof.ChapterWignerOrbitClassification.hermOfMom_spaceRefMom (m : ℝ) :
    hermOfMom (spaceRefMom m) = !![(m : ℂ), 0; 0, -(m : ℂ)] := by sorry
