-- Prove2me | Theorems.hex_53.hex_a8.Thm_GlobalTheory_UnipotentCongruenceInverse_cong_block
-- name    : GlobalTheory.UnipotentCongruenceInverse.cong_block
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:24.740278+00:00
-- url     : https://prove2.me/theorems/53a890ec-b69d-5d93-af97-78bf5bcd290d
-- title:
--   Unipotent Congruence Inverse: cong block
-- statement:
--   The Unipotent Congruence Inverse construction uses the cong block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Decomposition.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Decomposition.lean#L119-L125

import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_91.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Decomposition
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.UnipotentCongruenceInverse
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {β : Type} [Fintype β] [DecidableEq β]

theorem GlobalTheory.UnipotentCongruenceInverse.cong_block {e : R} {x : Matrix β β A} (hx : (1 - e) • (x - 1) = 0) :
    (1 - e) • (fromBlocks x (0 : Matrix β β A) (0 : Matrix β β A) (1 : Matrix β β A) - 1) = 0 := by sorry
