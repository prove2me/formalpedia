-- Prove2me | Theorems.hex_8c.hex_25.Thm_Formalism_L2_SG_Pf_Cnt_notIntDens_of
-- name    : Formalism.L2.SG.Pf.Cnt.notIntDens_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:00:44.068427+00:00
-- url     : https://prove2.me/theorems/8c253092-f7d9-50f1-b6f0-fe75e00093a9
-- title:
--   Cnt: not Int Dens of
-- statement:
--   The Cnt construction uses the not Int Dens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensEqZeroOfNotMem.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensEqZeroOfNotMem.lean#L64-L71

import Mathlib
import Definitions.hex_a6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensCut
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.Cnt.notIntDens_of (h1 : LocSelfDual) (hG : GaPlusIntMM) : NotIntDens := by sorry
