-- Prove2me | Theorems.hex_82.hex_c9.Thm_BookProof_HashimotoShiftInvert_invShiftOperator_symmetricOn
-- name    : BookProof.HashimotoShiftInvert.invShiftOperator_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-03T14:08:51.486152+00:00
-- url     : https://prove2.me/theorems/82c9b3e5-29cf-4831-b6dc-1cf0bdd6cb55
-- title:
--   The Lean 4 theorem `invShiftOperator_symmetricOn` in the `ChapterHashimotoShiftInvert` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.HashimotoShiftInvert.invShiftOperator_symmetricOn` from the timepiece Lean 4 formalization (source chapter `BookProof/ChapterHashimotoShiftInvert.lean`).
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterHashimotoShiftInvert.lean

-- Generated from ChapterHashimotoShiftInvert.lean — theorem BookProof.HashimotoShiftInvert.invShiftOperator_symmetricOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_a2.hex_fb.Def_ChapterYangMillsFriedrichsLimit
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
open BookProof.HashimotoShiftInvert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {Dom : Submodule ℂ F}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Dom : Submodule ℂ F}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.YangMillsFriedrichsLimit
open BookProof.HermiteGalerkin
open Filter Topology

theorem BookProof.HashimotoShiftInvert.invShiftOperator_symmetricOn (R : F →L[ℂ] F) (hinj : Function.Injective R) (γ : ℝ)
    (hR : IsSelfAdjoint R) :
    SymmetricOn (LinearMap.range (R : F →ₗ[ℂ] F)) (invShiftOperator R hinj γ) := by sorry
