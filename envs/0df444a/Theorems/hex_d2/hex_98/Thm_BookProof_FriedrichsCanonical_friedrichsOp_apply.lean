-- Prove2me | Theorems.hex_d2.hex_98.Thm_BookProof_FriedrichsCanonical_friedrichsOp_apply
-- name    : BookProof.FriedrichsCanonical.friedrichsOp_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:37:40.384016+00:00
-- url     : https://prove2.me/theorems/d298e859-832d-46c8-9c16-ea8dde0c410d
-- title:
--   `BookProof.FriedrichsCanonical.friedrichsOp_apply` (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (y : friedrichsDomain P) : friedrichsOp P hdense y = preim (friedrichsResolvent
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.friedrichsOp_apply` (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (y : friedrichsDomain P) : friedrichsOp P hdense y = preim (friedrichsResolvent P) y - ((1 : ℝ) : ℂ) • (y : F)
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.friedrichsOp_apply`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.friedrichsOp_apply
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.FriedrichsCanonical.friedrichsOp_apply (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (y : friedrichsDomain P) :
    friedrichsOp P hdense y
      = preim (friedrichsResolvent P) y - ((1 : ℝ) : ℂ) • (y : F) := by sorry
