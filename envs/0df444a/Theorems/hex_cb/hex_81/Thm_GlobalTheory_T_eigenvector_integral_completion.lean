-- Prove2me | Theorems.hex_cb.hex_81.Thm_GlobalTheory_T_eigenvector_integral_completion
-- name    : GlobalTheory.T.eigenvector_integral_completion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:39:33.331336+00:00
-- url     : https://prove2.me/theorems/cb81cb2d-6d51-5e00-92f0-56a1a7fcfa5e
-- title:
--   T: eigenvector integral completion
-- statement:
--   The T construction uses the eigenvector integral completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorIntegralCompletionStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorIntegralCompletionStatement.lean#L9-L16

import Mathlib
import Definitions.hex_ba.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletion
import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenvector_integral_completion : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Type) [Field F] [CharZero F] (R : Subring F)
    (N : ℕ) (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ) (τ : E →+* F) (y : Fin N → F), (∀ i, y i ∈ R) →
    (∀ a : 𝓞 E, ((ρ a).map (Int.castRingHom F)).mulVec y = τ (a : E) • y) →
    ∀ r : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → F, (∀ k, r k ∈ R) →
    ∃ z : Fin N → F, (∀ i, z i ∈ R) ∧ ∀ P : Matrix (Fin N) (Fin N) F,
      (∀ a : 𝓞 E, P * (ρ a).map (Int.castRingHom F) = τ (a : E) • P) →
      P.mulVec z = (∑ k, r k * τ ((integralBasis E).traceDual k)) • P.mulVec y := by sorry
