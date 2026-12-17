-- Prove2me | Theorems.hex_c9.hex_c9.Thm_GlobalTheory_RingChain_MapDown_mv_add
-- name    : GlobalTheory.RingChain.MapDown.mv_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:59:11.628399+00:00
-- url     : https://prove2.me/theorems/c9c911a6-2685-55a4-9632-c0eb24506fd1
-- title:
--   Map Down: mv add
-- statement:
--   The Map Down construction uses the mv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L24-L26

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MapDown
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {h : ℕ}

theorem GlobalTheory.RingChain.MapDown.mv_add (φ : A →+* B) (M : Matrix (Fin h) (Fin h) ℤ) (x y : Fin h → A) :
    mv φ M (x + y) = mv φ M x + mv φ M y := by sorry
