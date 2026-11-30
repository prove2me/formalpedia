-- Prove2me | Theorems.hex_75.hex_95.Thm_GlobalTheory_Forms_projective_of_int
-- name    : GlobalTheory.Forms.projective_of_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:14:04.698045+00:00
-- url     : https://prove2.me/theorems/75956f16-124c-5886-821e-d540eab20619
-- title:
--   Forms: projective of int
-- statement:
--   The Forms construction uses the projective of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L24-L30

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
variable (O : Type*) [CommRing O] (X : Type*) [AddCommGroup X] [Module O X]

theorem GlobalTheory.Forms.projective_of_int [IsDedekindDomain O] [Module.Finite ℤ O] [Module.Finite ℤ X]
    [Module.IsTorsionFree ℤ X] : Module.Projective O X := by sorry
