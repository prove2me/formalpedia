-- Prove2me | Theorems.hex_a9.hex_41.Thm_Formalism_L2_SG_Pf_BlockPermutation_blkOf_pinv
-- name    : Formalism.L2.SG.Pf.BlockPermutation.blkOf_pinv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:16:32.088641+00:00
-- url     : https://prove2.me/theorems/a941bb27-7195-5f3a-a0d7-87fb87d238e9
-- title:
--   Block Permutation: blk Of pinv
-- statement:
--   The Block Permutation construction uses the blk Of pinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LtOfBlkOfLt.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LtOfBlkOfLt.lean#L109-L110

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
variable {K : Type*} [Field K]
variable {N : ℕ} (p : Point K N)

theorem Formalism.L2.SG.Pf.BlockPermutation.blkOf_pinv (a : Fin N) : blkOf p.1 (pinv p a).val = blkOf p.1 a.val := by sorry
