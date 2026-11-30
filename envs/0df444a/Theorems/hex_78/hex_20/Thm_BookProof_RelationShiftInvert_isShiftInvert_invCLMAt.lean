-- Prove2me | Theorems.hex_78.hex_20.Thm_BookProof_RelationShiftInvert_isShiftInvert_invCLMAt
-- name    : BookProof.RelationShiftInvert.isShiftInvert_invCLMAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:58:54.361445+00:00
-- url     : https://prove2.me/theorems/7820aa16-f8c4-458a-b1ea-4edbe45adec4
-- title:
--   `BookProof.RelationShiftInvert.isShiftInvert_invCLMAt` (hT : IsNonnegSelfAdjoint T) (hsv : ∀ w : F, ((0 : F), w) ∈ T → w = 0) {γ : ℝ} (hγ : 0 < γ) : IsShiftInvert (relOp hsv) γ (in
-- statement:
--   Prove the following Lean 4 theorem from `ChapterRelationShiftInvert`.
--
--   `BookProof.RelationShiftInvert.isShiftInvert_invCLMAt` (hT : IsNonnegSelfAdjoint T) (hsv : ∀ w : F, ((0 : F), w) ∈ T → w = 0) {γ : ℝ} (hγ : 0 < γ) : IsShiftInvert (relOp hsv) γ (invCLMAt hT hγ)
--
--   Formalization note: Lean 4 identifier `BookProof.RelationShiftInvert.isShiftInvert_invCLMAt`.

-- Generated from ChapterRelationShiftInvert.lean — theorem BookProof.RelationShiftInvert.isShiftInvert_invCLMAt
import Definitions.hex_65.hex_91.Def_ChapterPositiveSquareRootUnique
import Definitions.hex_97.hex_c0.Def_ChapterNonnegSquareRoot
import Definitions.hex_3e.hex_94.Def_ChapterNonnegResolvent
import Definitions.hex_30.hex_c1.Def_ChapterNonnegUnitaryGroup
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_0b.hex_24.Def_ChapterRelationShiftInvert
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
open BookProof.QgOuterFockFL



open BookProof.PositiveSquareRoot
open BookProof.HashimotoShiftInvert
open BookProof.NonnegSquareRoot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {T T₁ T₂ : Submodule ℂ (F × F)}

theorem BookProof.RelationShiftInvert.isShiftInvert_invCLMAt (hT : IsNonnegSelfAdjoint T)
    (hsv : ∀ w : F, ((0 : F), w) ∈ T → w = 0) {γ : ℝ} (hγ : 0 < γ) :
    IsShiftInvert (relOp hsv) γ (invCLMAt hT hγ) := by sorry
