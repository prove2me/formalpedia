-- Prove2me | Theorems.hex_a1.hex_9a.Thm_BookProof_FriedrichsCanonical_dom_le_formDomain
-- name    : BookProof.FriedrichsCanonical.dom_le_formDomain
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:37:13.910183+00:00
-- url     : https://prove2.me/theorems/a19a0f90-bf8f-4ef1-954a-fea9b5799640
-- title:
--   `BookProof.FriedrichsCanonical.dom_le_formDomain` (P : PosSymOp F) : P.dom ≤ formDomain P
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.dom_le_formDomain` (P : PosSymOp F) : P.dom ≤ formDomain P
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.dom_le_formDomain`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.dom_le_formDomain
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.QgOuterFockFL
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.FriedrichsCanonical.dom_le_formDomain (P : PosSymOp F) : P.dom ≤ formDomain P := by sorry
