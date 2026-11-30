-- Prove2me | Theorems.hex_9e.hex_1d.Thm_GlobalTheory_CmIdealGlue_natCast_tmul
-- name    : GlobalTheory.CmIdealGlue.natCast_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:53:54.881595+00:00
-- url     : https://prove2.me/theorems/9e1d494f-9018-49bc-a924-5c44e6789a29
-- title:
--   Cm Ideal Glue: nat Cast tmul
-- statement:
--   The Cm Ideal Glue construction uses the nat Cast tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L8-L10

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

theorem GlobalTheory.CmIdealGlue.natCast_tmul (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (b : Λ) :
    ((n : ℤ_[ℓ]) ⊗ₜ[ℤ] b) = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] ((n : Λ) * b) := by sorry
