-- Prove2me | Theorems.hex_6a.hex_b5.Thm_BookProof_FriedrichsCanonical_resolvent_mem_friedrichsDomain
-- name    : BookProof.FriedrichsCanonical.resolvent_mem_friedrichsDomain
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:37:20.092447+00:00
-- url     : https://prove2.me/theorems/6ab5fbd8-d136-45f4-8684-c1b58d5e8b61
-- title:
--   `BookProof.FriedrichsCanonical.resolvent_mem_friedrichsDomain` (P : PosSymOp F) (u : F) : friedrichsResolvent P u ∈ friedrichsDomain P
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.resolvent_mem_friedrichsDomain` (P : PosSymOp F) (u : F) : friedrichsResolvent P u ∈ friedrichsDomain P
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.resolvent_mem_friedrichsDomain`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.resolvent_mem_friedrichsDomain
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.FriedrichsCanonical.resolvent_mem_friedrichsDomain (P : PosSymOp F) (u : F) :
    friedrichsResolvent P u ∈ friedrichsDomain P := by sorry
