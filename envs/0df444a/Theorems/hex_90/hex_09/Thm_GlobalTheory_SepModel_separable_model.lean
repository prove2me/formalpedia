-- Prove2me | Theorems.hex_90.hex_09.Thm_GlobalTheory_SepModel_separable_model
-- name    : GlobalTheory.SepModel.separable_model
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:33.998084+00:00
-- url     : https://prove2.me/theorems/9009920b-c7ec-53ec-a4d1-82ac0a1deb07
-- title:
--   Sep Model: separable model
-- statement:
--   The Sep Model construction uses the separable model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CycleListPermInvariant.lean#L53-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CycleListPermInvariant.lean#L53-L74

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.SepModel

theorem GlobalTheory.SepModel.separable_model (F : Type) [Field F] [NumberField F] (p : Polynomial F) (hp : p.Separable) :
    ∃ N : ℕ, 0 < N ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N →
      ∃ q : Polynomial (cenOrder ℓ F), q.map ((cenOrder ℓ F).val : cenOrder ℓ F →+* ℚ_[ℓ] ⊗[ℚ] F) =
        p.map (Algebra.TensorProduct.includeRight : F →ₐ[ℚ] ℚ_[ℓ] ⊗[ℚ] F).toRingHom ∧ q.Separable := by sorry
