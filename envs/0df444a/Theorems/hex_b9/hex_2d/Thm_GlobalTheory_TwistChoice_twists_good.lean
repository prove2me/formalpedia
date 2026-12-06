-- Prove2me | Theorems.hex_b9.hex_2d.Thm_GlobalTheory_TwistChoice_twists_good
-- name    : GlobalTheory.TwistChoice.twists_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:19:11.081835+00:00
-- url     : https://prove2.me/theorems/b92d89c9-db70-5a18-92aa-c4cec12fb643
-- title:
--   Twist Choice: twists good
-- statement:
--   The Twist Choice construction uses the twists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L833-L858
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L833-L858

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}

theorem GlobalTheory.TwistChoice.twists_good :
    (∀ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (𝒬 : ∀ D : D7, IntegralHeckeForms.XD D → Prop),
      FirstInputs D₀ E₀ N₀ → TwoSteps (fun D₁ E₁ V => ReadElsewhere D₁ ∧ Rebuild 𝒬 D₁ E₁ V) A D₀ E₀ →
      ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D E ∧ NChTie D C ∧ MadeFrom D₀ E₀ N₀ A D C E ∧
        TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩) ∧
    (∀ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (𝒬 : ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop),
      FirstInputs D₀ E₀ N₀ → TwoSteps (RebuildTied 𝒬) A D₀ E₀ →
      ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D C E ∧ NChTie D C ∧ MadeFrom D₀ E₀ N₀ A D C E ∧
        TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩) ∧
    (∀ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D),
      FirstInputs D₀ E₀ N₀ → MadeFrom D₀ E₀ N₀ A D C E → NChTie D C → IsGalois ℚ ↥D.LL0 →
      TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩) ∧
    (∀ (eps : ℝ) (Fm : FamP eps), FamBuilt Fm → TwGood Fm) ∧
    (∀ 𝒞 : FamClass, Closed 𝒞 (fun Fm _ => FamBuilt Fm) → Closed 𝒞 fun Fm _ => TwGood Fm) ∧
    ∀ (𝒞 : FamClass) (eps x0 : ℝ) (J : ℝ → Type) (𝒬 : ∀ x, J x → ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop),
      (∀ x, x0 ≤ x → ∀ j, ∃ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ),
        FirstInputs D₀ E₀ N₀ ∧ TwoSteps (RebuildTied (𝒬 x j)) A D₀ E₀) → Assembles 𝒞 eps x0 J 𝒬 →
      ∃ Fm : FamP eps, 𝒞 Fm ∧ FamBuilt Fm ∧ TwGood Fm := by sorry
