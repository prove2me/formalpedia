-- Prove2me | Theorems.hex_cd.hex_ef.Thm_GlobalTheory_CmIdealGlue_natCast_eq
-- name    : GlobalTheory.CmIdealGlue.natCast_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:56.815592+00:00
-- url     : https://prove2.me/theorems/cdef347e-bf8a-468c-8394-11dba4c49d4c
-- title:
--   Cm Ideal Glue: nat Cast eq
-- statement:
--   The Cm Ideal Glue construction uses the nat Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L12-L14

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

theorem GlobalTheory.CmIdealGlue.natCast_eq (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ((n : ℤ_[ℓ] ⊗[ℤ] Λ)) = (n : ℤ_[ℓ]) ⊗ₜ[ℤ] (1 : Λ) := by sorry
