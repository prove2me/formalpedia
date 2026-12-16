-- Prove2me | Theorems.hex_58.hex_ee.Thm_GlobalTheory_Plug_largeBaseProperty_rayProperty
-- name    : GlobalTheory.Plug.largeBaseProperty_rayProperty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:42:07.910013+00:00
-- url     : https://prove2.me/theorems/58eecfba-9fd2-52f3-a79d-400ff5e18eeb
-- title:
--   Plug: large Base Property ray Property
-- statement:
--   The Plug construction uses the large Base Property ray Property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LargeBaseRayCondition.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LargeBaseRayCondition.lean#L64-L69

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CardKPNeZero
import Definitions.hex_4f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFinsetContainsRayField
import Definitions.hex_f5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LargeBaseRayCondition
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
set_option autoImplicit false
noncomputable section
open GlobalTheory.Plug.RayLarge

theorem GlobalTheory.Plug.largeBaseProperty_rayProperty : GlobalTheory.NT.RayField → ∀ (KP : ∀ B : Base, Fr B.toPre → Prop) (Q : V4.Slot), LargeBaseCondition KP Q RayPosition := by sorry
