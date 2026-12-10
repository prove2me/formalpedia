-- Prove2me | Theorems.hex_cd.hex_aa.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_pinned_iff
-- name    : GlobalTheory.Mem.Top.Bl.LayerTwoModel.pinned_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:02:24.664894+00:00
-- url     : https://prove2.me/theorems/cdaa69dc-e9a2-5f70-940d-da990126c45e
-- title:
--   Layer Two Model: pinned iff
-- statement:
--   The Layer Two Model construction uses the pinned iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTiedOfIsRecG.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTiedOfIsRecG.lean#L92-L100

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.LayerTwoModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
open Formalism.MainNotions.G Formalism.UG Formalism.L2.Forms Formalism.L2.G
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem GlobalTheory.Mem.Top.Bl.LayerTwoModel.pinned_iff (w : ColW B f T) : Pinned K B f T w ↔ TC.IsTw w.I ∧ ColIn.JetsIn w.I ∧ Half B w.I.sel := by sorry
