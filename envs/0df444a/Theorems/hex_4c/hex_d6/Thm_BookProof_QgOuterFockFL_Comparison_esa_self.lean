-- Prove2me | Theorems.hex_4c.hex_d6.Thm_BookProof_QgOuterFockFL_Comparison_esa_self
-- name    : BookProof.QgOuterFockFL.Comparison.esa_self
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:33:15.111461+00:00
-- url     : https://prove2.me/theorems/4cd659ba-bb7d-4264-ad0d-89f954f4029d
-- title:
--   `BookProof.QgOuterFockFL.Comparison.esa_self` [CompleteSpace F] (C : Comparison F) : EssentiallySelfAdjointOn C.dom C.op
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.Comparison.esa_self` [CompleteSpace F] (C : Comparison F) : EssentiallySelfAdjointOn C.dom C.op
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.Comparison.esa_self`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.Comparison.esa_self
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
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

theorem BookProof.QgOuterFockFL.Comparison.esa_self [CompleteSpace F] (C : Comparison F) :
    EssentiallySelfAdjointOn C.dom C.op := by sorry
