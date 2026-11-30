-- Prove2me | Theorems.hex_c3.hex_58.Thm_BookProof_QgOuterFockFL_qgOuterFriedN_surj
-- name    : BookProof.QgOuterFockFL.qgOuterFriedN_surj
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:46:46.712791+00:00
-- url     : https://prove2.me/theorems/c3588190-3db0-4e95-8b5b-a4b65bc7468d
-- title:
--   `BookProof.QgOuterFockFL.qgOuterFriedN_surj` (f : qgOuterFock) : ∃ x : qgOuterFriedDom, qgOuterFriedN x + (x : qgOuterFock) = f
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.qgOuterFriedN_surj` (f : qgOuterFock) : ∃ x : qgOuterFriedDom, qgOuterFriedN x + (x : qgOuterFock) = f
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.qgOuterFriedN_surj`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.qgOuterFriedN_surj
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
open BookProof.HermiteProductCore
open BookProof.QgOuterFock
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
variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]
variable (C : ∀ i, Comparison (G i))
variable (H : ∀ i, (C i).dom →ₗ[ℂ] G i)
variable {C H}

theorem BookProof.QgOuterFockFL.qgOuterFriedN_surj (f : qgOuterFock) :
    ∃ x : qgOuterFriedDom, qgOuterFriedN x + (x : qgOuterFock) = f := by sorry
