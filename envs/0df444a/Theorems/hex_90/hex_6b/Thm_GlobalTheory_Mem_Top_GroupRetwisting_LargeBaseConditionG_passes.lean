-- Prove2me | Theorems.hex_90.hex_6b.Thm_GlobalTheory_Mem_Top_GroupRetwisting_LargeBaseConditionG_passes
-- name    : GlobalTheory.Mem.Top.GroupRetwisting.LargeBaseConditionG.passes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:14:39.402024+00:00
-- url     : https://prove2.me/theorems/906b9118-4c1c-52a4-b38e-53b1025689d6
-- title:
--   Large Base Condition G: passes
-- statement:
--   The Large Base Condition G construction uses the passes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotBaseCondFalse.lean#L196-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotBaseCondFalse.lean#L196-L205

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.GroupRetwisting.LargeBaseConditionG.passes {KP : BaseP} {Q Q' R : V4.Slot} (h : LargeBaseConditionG KP Q R) (h1 : ExTrueG KP Q) (h2 : ExportG Q) (h3 : RetwistG Q Q') :
    ExTrueG KP (fun K X f T c => Q K X f T c ∧ R K X f T c) ∧ ExportG (fun K X f T c => Q K X f T c ∧ R K X f T c) ∧
      RetwistG (fun K X f T c => Q K X f T c ∧ R K X f T c) fun K X f T c => Q' K X f T c ∧ R K X f T c := by sorry
