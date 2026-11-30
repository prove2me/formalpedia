-- Prove2me | Theorems.hex_c0.hex_3f.Thm_GlobalTheory_Forms_coe_expTwoPiI
-- name    : GlobalTheory.Forms.coe_expTwoPiI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:32:05.166463+00:00
-- url     : https://prove2.me/theorems/c03f740b-1a3f-5f4f-bf75-a6f7c7fbdb16
-- title:
--   Forms: coe exp Two Pi I
-- statement:
--   The Forms construction uses the coe exp Two Pi I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L259-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L259-L260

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

theorem GlobalTheory.Forms.coe_expTwoPiI (z : ℂ) :
    ((expTwoPiI z).toMul : ℂ) = Complex.exp (2 * Real.pi * Complex.I * z) := by sorry
