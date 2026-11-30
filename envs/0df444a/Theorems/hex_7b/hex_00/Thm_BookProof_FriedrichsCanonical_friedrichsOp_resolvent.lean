-- Prove2me | Theorems.hex_7b.hex_00.Thm_BookProof_FriedrichsCanonical_friedrichsOp_resolvent
-- name    : BookProof.FriedrichsCanonical.friedrichsOp_resolvent
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T13:46:33.712116+00:00
-- url     : https://prove2.me/theorems/7b00a813-f377-4046-8fdf-bc4afee3d14e
-- title:
--   `BookProof.FriedrichsCanonical.friedrichsOp_resolvent` (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (u : F) : friedrichsOp P hdense ⟨friedrichsResolvent P u, resolvent_mem_fri
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.friedrichsOp_resolvent` (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (u : F) : friedrichsOp P hdense ⟨friedrichsResolvent P u, resolvent_mem_friedrichsDomain P u⟩ = u - friedrichsResolvent P u
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.friedrichsOp_resolvent`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.friedrichsOp_resolvent
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
import Theorems.hex_6a.hex_b5.Thm_BookProof_FriedrichsCanonical_resolvent_mem_friedrichsDomain
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.QgOuterFockFL
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.FriedrichsCanonical.friedrichsOp_resolvent (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (u : F) :
    friedrichsOp P hdense ⟨friedrichsResolvent P u, resolvent_mem_friedrichsDomain P u⟩
      = u - friedrichsResolvent P u := by sorry
