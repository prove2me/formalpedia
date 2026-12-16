-- Prove2me | Theorems.hex_d5.hex_85.Thm_GlobalTheory_ModelHodgeBlocks_conjTranspose_transpose_eq_map
-- name    : GlobalTheory.ModelHodgeBlocks.conjTranspose_transpose_eq_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:17:17.982493+00:00
-- url     : https://prove2.me/theorems/d5857a55-5200-544b-a6d5-f739591ed12f
-- title:
--   Model Hodge Blocks: conj Transpose transpose eq map
-- statement:
--   The Model Hodge Blocks construction uses the conj Transpose transpose eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L10-L12

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_92.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotient
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory GlobalTheory.ModelHodgeBlocks

theorem GlobalTheory.ModelHodgeBlocks.conjTranspose_transpose_eq_map {p q : ℕ} (Z : Matrix (Fin p) (Fin q) ℂ) :
    Zᴴᵀ = Z.map (starRingEnd ℂ) := by sorry
