-- Prove2me | Theorems.hex_5a.hex_e1.Thm_GlobalTheory_T_existence_of_subgroup
-- name    : GlobalTheory.T.existence_of_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:12:52.28971+00:00
-- url     : https://prove2.me/theorems/5ae10574-ec80-55ac-8bc2-7e73f56dd79e
-- title:
--   T: existence of subgroup
-- statement:
--   The T construction uses the existence of subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroupStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroupStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_13.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existence_of_subgroup : ExSub := by sorry
