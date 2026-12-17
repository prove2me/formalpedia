-- Prove2me | Theorems.hex_a7.hex_0d.Thm_GlobalTheory_RingChain_MapDown_mv_apply
-- name    : GlobalTheory.RingChain.MapDown.mv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:05:50.5365+00:00
-- url     : https://prove2.me/theorems/a70d05fe-7ec5-579b-893a-4def1b297310
-- title:
--   Map Down: mv apply
-- statement:
--   The Map Down construction uses the mv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L14-L16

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

theorem GlobalTheory.RingChain.MapDown.mv_apply (φ : A →+* B) (M : Matrix (Fin h) (Fin h) ℤ) (x : Fin h → A) (i : Fin h) :
    mv φ M x i = ∑ k, (M i k : B) * φ (x k) := by sorry
