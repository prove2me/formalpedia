-- Prove2me | Theorems.hex_c6.hex_f2.Thm_P2M_Formalism_L2_SG_Pf_BlockPermutation_conj__apply_44b357a32d79
-- name    : P2M_Formalism_L2_SG_Pf_BlockPermutation_conj__apply_44b357a32d79
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:35:41.965197+00:00
-- url     : https://prove2.me/theorems/c6f232a4-cffc-5d40-877d-9551cc665b10
-- title:
--   P2 M Formalism L2 SG Pf Block Permutation conj  apply 44b357a32d79: P2 M Formalism L2 SG Pf Block Permutation conj  apply 44b357a32d79
-- statement:
--   The P2 M Formalism L2 SG Pf Block Permutation conj  apply 44b357a32d79 construction uses the P2 M Formalism L2 SG Pf Block Permutation conj  apply 44b357a32d79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfStG.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfStG.lean#L47-L52

import Mathlib
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d6.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfStG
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj Matrix
variable {K : Type*} [Field K] {N : ℕ} (p : Point K N)

theorem P2M_Formalism_L2_SG_Pf_BlockPermutation_conj__apply_44b357a32d79 (M : Matrix (Fin N) (Fin N) K) (i j : Fin N) :
    (ptMat p * M * (ptMat p)⁻¹) i j = cv p i * M (pinv p i) (pinv p j) * (cv p j)⁻¹ := by sorry

alias «Formalism».«L2».«SG».«Pf».«BlockPermutation».«conj'_apply» := P2M_Formalism_L2_SG_Pf_BlockPermutation_conj__apply_44b357a32d79
