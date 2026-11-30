-- Prove2me | Theorems.hex_60.hex_37.Thm_GlobalTheory_CmIdealGlue_toQuot_tmul
-- name    : GlobalTheory.CmIdealGlue.toQuot_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:54:00.38523+00:00
-- url     : https://prove2.me/theorems/60370bec-9dc1-4372-b8ac-d1a1d750c562
-- title:
--   Cm Ideal Glue: to Quot tmul
-- statement:
--   The Cm Ideal Glue construction uses the to Quot tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L57-L59

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]

theorem GlobalTheory.CmIdealGlue.toQuot_tmul (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) (a : Λ) :
    toQuot ℓ k ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] a) = Ideal.Quotient.mk _ a := by sorry
