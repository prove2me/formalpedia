-- Prove2me | Theorems.hex_aa.hex_04.Thm_GlobalTheory_denseRange_map_ratCast
-- name    : GlobalTheory.denseRange_map_ratCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:07.83795+00:00
-- url     : https://prove2.me/theorems/aa0432dd-3928-49b6-a64b-4cccbc4bce5c
-- title:
--   Global Theory: dense Range map rat Cast
-- statement:
--   The Global Theory construction uses the dense Range map rat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L30-L34

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]

theorem GlobalTheory.denseRange_map_ratCast {n : Type} :
    DenseRange (fun B : Matrix n n ℚ => B.map (Rat.castHom ℝ)) := by sorry
