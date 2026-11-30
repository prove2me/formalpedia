-- Prove2me | Theorems.hex_aa.hex_5c.Thm_GlobalTheory_Forms_free_balTensor
-- name    : GlobalTheory.Forms.free_balTensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:01.295929+00:00
-- url     : https://prove2.me/theorems/aa5ce6e4-913d-5a4a-81b3-b423c0986284
-- title:
--   Forms: free bal Tensor
-- statement:
--   The Forms construction uses the free bal Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L234-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L234-L240

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]

theorem GlobalTheory.Forms.free_balTensor {w : O} (hw : w + star w = 1) [Module.Finite ℤ X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    Module.Free ℤ ((X ⊗[ℤ] X) ⧸ balTensorRel O X) := by sorry
