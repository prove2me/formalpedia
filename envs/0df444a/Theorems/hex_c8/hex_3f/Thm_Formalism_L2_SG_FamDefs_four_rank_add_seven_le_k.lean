-- Prove2me | Theorems.hex_c8.hex_3f.Thm_Formalism_L2_SG_FamDefs_four_rank_add_seven_le_k
-- name    : Formalism.L2.SG.FamDefs.four_rank_add_seven_le_k
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:58:13.320283+00:00
-- url     : https://prove2.me/theorems/c83fd948-cd05-5bff-9dbd-5f2d33b465d3
-- title:
--   Fam Defs: four rank add seven le k
-- statement:
--   The Fam Defs construction uses the four rank add seven le k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L240-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L240-L250

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.FamDefs.four_rank_add_seven_le_k {Cg cb Cw cT CT C0 C' Cl : ℝ} {large₂ : SizeData₂ D} (hc : Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u') :
    4 * D.R.rS + 7 ≤ D.R.k := by sorry
