-- Prove2me | Theorems.hex_b6.hex_bc.Thm_Formalism_L2_SG_Pf_Cnt_fibre_counting_holds
-- name    : Formalism.L2.SG.Pf.Cnt.fibre_counting_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:32:50.621709+00:00
-- url     : https://prove2.me/theorems/b6bc5aff-4283-53d5-ba20-38838001d800
-- title:
--   Cnt: fibre counting holds
-- statement:
--   The Cnt construction uses the fibre counting holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/OrthogonalProjections.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/OrthogonalProjections.lean#L12-L26

import Mathlib
import Definitions.hex_1f.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ImportsBis
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OrthogonalProjections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.G6 Formalism.L2.SG.Pf.OrthogonalProjections

theorem Formalism.L2.SG.Pf.Cnt.fibre_counting_holds : FibCount := by sorry
