-- Prove2me | Theorems.hex_74.hex_13.Thm_BookProof_QgOuterFockFL_mem_dsDom
-- name    : BookProof.QgOuterFockFL.mem_dsDom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:45:37.999678+00:00
-- url     : https://prove2.me/theorems/7413efdb-b1db-4ff8-be8f-157ac1602014
-- title:
--   `BookProof.QgOuterFockFL.mem_dsDom` {x : lp G 2} : x ∈ dsDom C ↔ (∀ i, (x : ∀ i, G i) i ∈ (C i).dom) ∧ Memℓp (fun i => opTot (C i).op ((x : ∀ i, G i) i)) 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.mem_dsDom` {x : lp G 2} : x ∈ dsDom C ↔ (∀ i, (x : ∀ i, G i) i ∈ (C i).dom) ∧ Memℓp (fun i => opTot (C i).op ((x : ∀ i, G i) i)) 2
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.mem_dsDom`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.mem_dsDom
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

theorem BookProof.QgOuterFockFL.mem_dsDom {x : lp G 2} :
    x ∈ dsDom C ↔ (∀ i, (x : ∀ i, G i) i ∈ (C i).dom) ∧
      Memℓp (fun i => opTot (C i).op ((x : ∀ i, G i) i)) 2 := by sorry
