-- Prove2me | Theorems.hex_b3.hex_f3.Thm_BookProof_QgOuterFockFL_harmFried_isPositiveSelfAdjointExtension
-- name    : BookProof.QgOuterFockFL.harmFried_isPositiveSelfAdjointExtension
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:46:19.311253+00:00
-- url     : https://prove2.me/theorems/b3f38a45-2d71-42e7-b1e6-4b5dfa5f1e7c
-- title:
--   `BookProof.QgOuterFockFL.harmFried_isPositiveSelfAdjointExtension` (d : ℕ) : IsPositiveSelfAdjointExtension (harmCore (d := d)) (harmFried d).op
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.harmFried_isPositiveSelfAdjointExtension` (d : ℕ) : IsPositiveSelfAdjointExtension (harmCore (d := d)) (harmFried d).op
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.harmFried_isPositiveSelfAdjointExtension`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.harmFried_isPositiveSelfAdjointExtension
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.HermiteProductCore
open BookProof.QgHermiteOscillator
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
variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]
variable (C : ∀ i, Comparison (G i))
variable (H : ∀ i, (C i).dom →ₗ[ℂ] G i)
variable {C H}

theorem BookProof.QgOuterFockFL.harmFried_isPositiveSelfAdjointExtension (d : ℕ) :
    IsPositiveSelfAdjointExtension (harmCore (d := d)) (harmFried d).op := by sorry
