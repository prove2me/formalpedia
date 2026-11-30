-- Prove2me | Theorems.hex_c5.hex_99.Thm_GlobalTheory_CmIdealGlue_isUnit_natCast
-- name    : GlobalTheory.CmIdealGlue.isUnit_natCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:45.46136+00:00
-- url     : https://prove2.me/theorems/c599f2ec-87b8-48a2-9526-79c2945f763e
-- title:
--   Cm Ideal Glue: is Unit nat Cast
-- statement:
--   The Cm Ideal Glue construction uses the is Unit nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L33-L37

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

theorem GlobalTheory.CmIdealGlue.isUnit_natCast (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hn : ¬ ℓ ∣ n) :
    IsUnit (n : ℤ_[ℓ] ⊗[ℤ] Λ) := by sorry
