-- Prove2me | Theorems.hex_bb.hex_30.Thm_GlobalTheory_FunObj_GivenAdm_mem_matLat_smul
-- name    : GlobalTheory.FunObj.GivenAdm.mem_matLat_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:14:45.107136+00:00
-- url     : https://prove2.me/theorems/bb301bc6-2f88-59bc-899c-8428ea138d97
-- title:
--   Given Adm: mem mat Lat smul
-- statement:
--   The Given Adm construction uses the mem mat Lat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L20-L22

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FunObj.GivenAdm.mem_matLat_smul {a b : Type*} {c : kˣ} {X : Matrix a b k} : X ∈ matLat a (c • SplitFlip.stdLat k b) ↔ CongM c X := by sorry
