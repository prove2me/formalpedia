-- Prove2me | Theorems.hex_b6.hex_d1.Thm_GlobalTheory_PlugPt_sideW_ties
-- name    : GlobalTheory.PlugPt.sideW_ties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:48:01.678503+00:00
-- url     : https://prove2.me/theorems/b6d142a8-eb22-5cfe-822a-4c51b02963bc
-- title:
--   Plug Pt: side W ties
-- statement:
--   The Plug Pt construction uses the side W ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SideWeightCompatibleRayField.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SideWeightCompatibleRayField.lean#L10-L21

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WPtFrame
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoreFrameCompatibleConstructedPointStatement
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightPsiChoiceTameStatement
import Definitions.hex_ed.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightExportLevelStatement
import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightCompatibleRayField
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.PlugPt.sideW_ties : GlobalTheory.NT.RayField → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (𝒮 : Slots) (ν : NRead hL 𝒮), CoreSlot 𝒮 → ∀ (K : Ctx) (p : WPt 𝒮 K), (sideW ν p).Ties p.O.ex.errX p.O.ex.xd := by sorry
