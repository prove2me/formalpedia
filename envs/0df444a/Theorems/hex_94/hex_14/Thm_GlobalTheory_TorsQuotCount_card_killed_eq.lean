-- Prove2me | Theorems.hex_94.hex_14.Thm_GlobalTheory_TorsQuotCount_card_killed_eq
-- name    : GlobalTheory.TorsQuotCount.card_killed_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:49.926439+00:00
-- url     : https://prove2.me/theorems/9414dcbc-dd71-4269-93b3-b9c8c57da9ad
-- title:
--   Tors Quot Count: card killed eq
-- statement:
--   The Tors Quot Count construction uses the card killed eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardKilledByIdealModIntEqAbsNormPow.lean#L55-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardKilledByIdealModIntEqAbsNormPow.lean#L55-L127

import Mathlib
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotPowSmulBoundsDvrFgModule
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
open GlobalTheory GlobalTheory.TorsQuotCount
variable {K : Type} [Field K] [NumberField K] {M : Type} [AddCommGroup M] [Module (𝓞 K) M]

theorem GlobalTheory.TorsQuotCount.card_killed_eq : ∀ (K : Type) [Field K] [NumberField K] (M : Type) [AddCommGroup M] [Module (𝓞 K) M],
    Module.Free ℤ M → Module.Finite ℤ M → ∀ (r : ℕ), Module.finrank ℤ M = r * Module.finrank ℚ K →
    ∀ (𝔟 : Ideal (𝓞 K)) (c : ℕ), 0 < c → (c : 𝓞 K) ∈ 𝔟 →
    Nat.card {x : M ⧸ (Ideal.span {(c : 𝓞 K)} • (⊤ : Submodule (𝓞 K) M)) // ∀ a ∈ 𝔟, a • x = 0} =
      Ideal.absNorm 𝔟 ^ r := by sorry
