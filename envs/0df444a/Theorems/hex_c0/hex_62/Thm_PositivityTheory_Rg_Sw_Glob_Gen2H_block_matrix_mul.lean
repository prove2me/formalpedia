-- Prove2me | Theorems.hex_c0.hex_62.Thm_PositivityTheory_Rg_Sw_Glob_Gen2H_block_matrix_mul
-- name    : PositivityTheory.Rg.Sw.Glob.Gen2H.block_matrix_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:26:07.117556+00:00
-- url     : https://prove2.me/theorems/c062ed22-1122-588d-bef6-ba9eecf5073c
-- title:
--   Gen2 H: block matrix mul
-- statement:
--   The Gen2 H construction uses the block matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean#L28-L33

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_2a.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_BlockLowerRightMulBlockMatrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.StdUnn
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Gen2H
variable {R : Type} [CommRing R] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Gen2H.block_matrix_mul (a b c d a' b' c' d' : Matrix (Fin n) (Fin n) R) :
    blk4 a b c d * blk4 a' b' c' d' =
      blk4 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by sorry
