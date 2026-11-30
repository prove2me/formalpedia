-- Prove2me | Theorems.hex_70.hex_78.Thm_GlobalTheory_KZ_ES_cyclotomicCharacter_frobV
-- name    : GlobalTheory.KZ.ES.cyclotomicCharacter_frobV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:03:05.989449+00:00
-- url     : https://prove2.me/theorems/7078059f-097f-5898-ad4a-476f16b6cd3b
-- title:
--   ES: cyclotomic Character frob V
-- statement:
--   The ES construction uses the cyclotomic Character frob V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharacterFrobV.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharacterFrobV.lean#L73-L90

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_43.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharacterFrobV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES

theorem GlobalTheory.KZ.ES.cyclotomicCharacter_frobV : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l q : ℕ) [Fact l.Prime],
    q.Prime → q ≠ l → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), FrobV V q s →
      (cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) = q := by sorry
