-- Prove2me | Theorems.hex_54.hex_b0.Thm_Formalism_L2_SG_Pf_Cnt_local_self_dual_holds
-- name    : Formalism.L2.SG.Pf.Cnt.local_self_dual_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:00:21.976577+00:00
-- url     : https://prove2.me/theorems/54b0f56e-574e-5402-a302-ae076a25183d
-- title:
--   Cnt: local self dual holds
-- statement:
--   The Cnt construction uses the local self dual holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LocalFormIntegralOnLattice.lean#L70-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LocalFormIntegralOnLattice.lean#L70-L162

import Mathlib
import Definitions.hex_a6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensCut
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f4.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalFormIntegralOnLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem Formalism.L2.SG.Pf.Cnt.local_self_dual_holds : LocSelfDual := by sorry
