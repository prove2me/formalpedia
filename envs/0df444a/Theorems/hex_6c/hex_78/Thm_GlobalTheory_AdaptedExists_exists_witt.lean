-- Prove2me | Theorems.hex_6c.hex_78.Thm_GlobalTheory_AdaptedExists_exists_witt
-- name    : GlobalTheory.AdaptedExists.exists_witt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:46:13.61925+00:00
-- url     : https://prove2.me/theorems/6c784f76-78f7-513b-99b2-15dc99e7c6d5
-- title:
--   Adapted Exists: exists witt
-- statement:
--   The Adapted Exists construction uses the exists witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L225-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L225-L278

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists

theorem GlobalTheory.AdaptedExists.exists_witt : ∀ (E : Type) [Field E] [StarRing E] (n m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (J : Matrix (Fin n) (Fin n) E) (T : Matrix (Fin n) κ E) (W W' : Submodule E (Fin n → E)), Jᴴ = J → J.det ≠ 0 → n = m + 2 * Fintype.card κ → LinearMap.range T.mulVecLin = W → Module.finrank E W = Fintype.card κ → Module.finrank E W' = Fintype.card κ → (∀ x ∈ W, ∀ y ∈ W, star x ⬝ᵥ (J *ᵥ y) = 0) → (∀ x ∈ W', ∀ y ∈ W', star x ⬝ᵥ (J *ᵥ y) = 0) → (∀ y ∈ W', (∀ x ∈ W, star x ⬝ᵥ (J *ᵥ y) = 0) → y = 0) → ∃ (T' : Matrix (Fin n) κ E) (B : Matrix (Fin n) (Fin m) E), LinearMap.range T'.mulVecLin = W' ∧ Tᴴ * J * T' = 1 ∧ (Bᴴ * J * B).det ≠ 0 ∧ ∀ z, z ∈ LinearMap.range B.mulVecLin ↔ ∀ t ∈ W ⊔ W', star t ⬝ᵥ (J *ᵥ z) = 0 := by sorry
