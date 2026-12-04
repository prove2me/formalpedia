-- Prove2me | Theorems.hex_81.hex_3c.Thm_GlobalTheory_LocOver_Check_ext_one
-- name    : GlobalTheory.LocOver.Check.ext_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:36.853285+00:00
-- url     : https://prove2.me/theorems/813c811e-1d8a-53c6-b01c-678c9f883842
-- title:
--   Check: ext one
-- statement:
--   The Check construction uses the ext one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OverOfIsTermOver.lean#L222-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OverOfIsTermOver.lean#L222-L222

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs
variable {D : D7}

theorem GlobalTheory.LocOver.Check.ext_one (p : PlF D) : Ext p (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) 1 := by sorry
