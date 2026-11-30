-- Prove2me | Theorems.hex_6b.hex_f4.Thm_GlobalTheory_CmIdealGlue_natCast_eq_tmul
-- name    : GlobalTheory.CmIdealGlue.natCast_eq_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:47:03.290416+00:00
-- url     : https://prove2.me/theorems/6bf4bc70-ba2d-4205-92cf-1ea2979aca94
-- title:
--   Cm Ideal Glue: nat Cast eq tmul
-- statement:
--   The Cm Ideal Glue construction uses the nat Cast eq tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L120-L122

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

theorem GlobalTheory.CmIdealGlue.natCast_eq_tmul (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (n : ℤ_[ℓ] ⊗[ℤ] Λ) = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (n : Λ) := by sorry
