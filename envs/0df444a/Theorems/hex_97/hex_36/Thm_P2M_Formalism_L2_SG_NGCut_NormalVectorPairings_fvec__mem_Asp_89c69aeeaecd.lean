-- Prove2me | Theorems.hex_97.hex_36.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec__mem_Asp_89c69aeeaecd
-- name    : P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec__mem_Asp_89c69aeeaecd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:26.46487+00:00
-- url     : https://prove2.me/theorems/97364372-352f-5ecb-a579-1979e0a4088d
-- title:
--   P2 M Formalism L2 SG NGCut Normal Vector Pairings fvec  mem Asp 89c69aeeaecd: P2 M Formalism L2 SG NGCut Normal Vector Pairings fvec  mem Asp 89c69aeeaecd
-- statement:
--   The P2 M Formalism L2 SG NGCut Normal Vector Pairings fvec  mem Asp 89c69aeeaecd construction uses the P2 M Formalism L2 SG NGCut Normal Vector Pairings fvec  mem Asp 89c69aeeaecd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FvecMemAsp.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FvecMemAsp.lean#L22-L23

import Mathlib
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FvecMemAsp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix
open Formalism.MainNotions.S Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec__mem_Asp_89c69aeeaecd (F : FlagG S r T) (F' : FlagG S r T') (a : Fin (r + 1)) : F'.fvec a ∈ Asp F F' := by sorry

alias «Formalism».«L2».«SG».«NGCut».«NormalVectorPairings».«fvec'_mem_Asp» := P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec__mem_Asp_89c69aeeaecd
