-- Prove2me | Theorems.hex_6d.hex_42.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Ex_h_pW_left
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex.h_pW_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:53:28.656492+00:00
-- url     : https://prove2.me/theorems/6d425e8e-206c-548b-9dc7-d95d24042e21
-- title:
--   Ex: h p W left
-- statement:
--   The Ex construction uses the h p W left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/InvMulOfUnitri.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/InvMulOfUnitri.lean#L29-L32

import Mathlib
import Definitions.hex_39.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NEqApply
import Definitions.hex_8e.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_InvMulOfUnitri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Matrix
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex.h_pW_left (y : (VS D).V) {w : (VS D).V} (hw : InW X w) : (VS D).hT y w = (VS D).hT (pW X y) w := by sorry
