-- Prove2me | Theorems.hex_49.hex_c6.Thm_GlobalTheory_ScalarSnakeLength_quotMap_surjective
-- name    : GlobalTheory.ScalarSnakeLength.quotMap_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T19:47:41.464108+00:00
-- url     : https://prove2.me/theorems/49c6707f-4de4-49bf-9b62-9ef5734b3d77
-- title:
--   Scalar Snake Length: quot Map surjective
-- statement:
--   The Scalar Snake Length construction uses the quot Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LengthEqKerAddRange.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LengthEqKerAddRange.lean#L104-L109

import Mathlib
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthEqKerAddRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.ScalarSnakeLength
variable {A : Type} [CommRing A]
variable {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module A M₁] [Module A M₂] [Module A M₃]

theorem GlobalTheory.ScalarSnakeLength.quotMap_surjective (g : M₂ →ₗ[A] M₃) (hg : Function.Surjective g) (b : A) :
    Function.Surjective (quotMap g b) := by sorry
