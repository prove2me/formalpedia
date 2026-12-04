-- Prove2me | Theorems.hex_ae.hex_8c.Thm_Formalism_L2_SG_Pf_MassDataPos_nnC_pos
-- name    : Formalism.L2.SG.Pf.MassDataPos.nnC_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:35:30.282809+00:00
-- url     : https://prove2.me/theorems/ae8c5a0a-e602-5b98-bf3a-87def5b4b7da
-- title:
--   Mass Data Pos: nn C pos
-- statement:
--   The Mass Data Pos construction uses the nn C pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataPos.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataPos.lean#L32-L43

import Mathlib
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b8.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarDisintegrationRealHolds
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataPos
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.MassDataPos.nnC_pos (r k g : ℕ) (hg : g.Prime) : 0 < nnC r k g := by sorry
