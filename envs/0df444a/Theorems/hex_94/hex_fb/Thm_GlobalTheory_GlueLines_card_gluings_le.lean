-- Prove2me | Theorems.hex_94.hex_fb.Thm_GlobalTheory_GlueLines_card_gluings_le
-- name    : GlobalTheory.GlueLines.card_gluings_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:49:49.465982+00:00
-- url     : https://prove2.me/theorems/94fb0822-4113-5d5a-8a66-ff3d1000b926
-- title:
--   Glue Lines: card gluings le
-- statement:
--   The Glue Lines construction uses the card gluings le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardUnimodularGluingsTwoLinesLe.lean#L218-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardUnimodularGluingsTwoLinesLe.lean#L218-L329

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_1a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.GlueLines
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
open MeasureTheory NumberField Matrix Finset
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]

theorem GlobalTheory.GlueLines.card_gluings_le : ∀ (E : Type) [Field E] [NumberField E] [StarRing E],
    _root_.Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ (β₁ β₂ : E) (N₁ N₂ : Submodule (𝓞 E) E) (𝔫 : Ideal (𝓞 E)), star β₁ = β₁ →
    star β₂ = β₂ → β₁ ≠ 0 → β₂ ≠ 0 → Submodule.IsLattice E N₁ → Submodule.IsLattice E N₂ →
    Submodule.span (𝓞 E) {t | ∃ x ∈ N₁, ∃ y ∈ N₁, t = star x * β₁ * y} =
      Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫 →
    ENat.card {M : Submodule (𝓞 E) (Fin 2 → E) // Submodule.IsLattice E M ∧
      (∀ x, x ∈ M ↔ ∀ y ∈ M, star y ⬝ᵥ ((Matrix.diagonal ![β₁, β₂]) *ᵥ x) ∈
        (algebraMap (𝓞 E) E).range) ∧
      (∀ t, t ∈ N₁ ↔ ![t, 0] ∈ M) ∧ ∀ t, t ∈ N₂ ↔ ![0, t] ∈ M} ≤ (Ideal.absNorm 𝔫 : ENat) := by sorry
