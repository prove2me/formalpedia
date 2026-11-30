-- Prove2me | Theorems.hex_73.hex_b2.Thm_Formalism_L2_SG_Pf_Cnt_jordan_splitting_exists
-- name    : Formalism.L2.SG.Pf.Cnt.jordan_splitting_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:04:18.018041+00:00
-- url     : https://prove2.me/theorems/73b25217-7e75-4aa6-bca0-bc85714d36d5
-- title:
--   Cnt: jordan splitting exists
-- statement:
--   The Cnt construction uses the jordan splitting exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/JordanSplittingExists.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/JordanSplittingExists.lean#L9-L12

import Definitions.hex_de.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_VdEqVJof
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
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

theorem Formalism.L2.SG.Pf.Cnt.jordan_splitting_exists : JordanExists := by sorry
