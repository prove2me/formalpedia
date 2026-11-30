-- Prove2me | Theorems.hex_d8.hex_53.Thm_BookProof_QgOuterFockFL_Comparison_isPositiveSelfAdjointExtension
-- name    : BookProof.QgOuterFockFL.Comparison.isPositiveSelfAdjointExtension
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:20:39.505327+00:00
-- url     : https://prove2.me/theorems/d8530239-3ada-4b6e-b7d4-d03bf2ca8f20
-- title:
--   `BookProof.QgOuterFockFL.Comparison.isPositiveSelfAdjointExtension` (C : Comparison F) {D : Submodule ℂ F} (H : D →ₗ[ℂ] F) (hHD : ∀ x : D, ∃ h : (x : F) ∈ C.dom, C.op ⟨(x : F), h⟩
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.Comparison.isPositiveSelfAdjointExtension` (C : Comparison F) {D : Submodule ℂ F} (H : D →ₗ[ℂ] F) (hHD : ∀ x : D, ∃ h : (x : F) ∈ C.dom, C.op ⟨(x : F), h⟩ = H x) : IsPositiveSelfAdjointExtension H C.op
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.Comparison.isPositiveSelfAdjointExtension`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.Comparison.isPositiveSelfAdjointExtension
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.NavierStokesFlow.CanonicalVector
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup
open BookProof.YangMillsFriedrichs
open BookProof.QgOuterFockFL


open scoped ENNReal


open BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.HashimotoShiftInvert
open BookProof.QgHermiteOscillator
open BookProof.HermiteProductCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QgOuterFockFL.Comparison.isPositiveSelfAdjointExtension (C : Comparison F) {D : Submodule ℂ F}
    (H : D →ₗ[ℂ] F) (hHD : ∀ x : D, ∃ h : (x : F) ∈ C.dom, C.op ⟨(x : F), h⟩ = H x) :
    IsPositiveSelfAdjointExtension H C.op := by sorry
