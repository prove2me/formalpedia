-- Prove2me | Theorems.hex_c5.hex_4a.Thm_CrystallineSemistableComparison_IterG_comp_eq
-- name    : CrystallineSemistableComparison.IterG.comp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:45.462895+00:00
-- url     : https://prove2.me/theorems/c54a0f27-c5fd-52b8-8afa-5b4faa198027
-- title:
--   Iter G: comp eq
-- statement:
--   The Iter G construction uses the comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/OmMorPullIndep.lean#L98-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/OmMorPullIndep.lean#L98-L118

import Mathlib
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_de.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_OmMorPullIndep
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.IterG
variable {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}

theorem CrystallineSemistableComparison.IterG.comp_eq {κ₁ κ₂ : O →+* b.R ⧸ b.I} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
    (ptA : F.ptK κ₂ ⟶ F.ptK κ₁) (dA : IsDPMorphism b.γ b.γ (RingHom.id b.R))
    (strA : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₂).obj B₀) (r : b.R),
      (ptA.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (RingHom.id b.R r)))
    (hA : ∀ a, RingHom.id b.R (c a) = c (RingHom.id Λ a))
    {σb : b.R →+* b.R} (dσ : IsDPMorphism b.γ b.γ σb) (ptB : F.ptK κ₁ ⟶ F.ptK κ₂)
    (strB : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₁).obj B₀) (r : b.R),
      (ptB.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (σb r)))
    (P : F.ptK κ₂ ⟶ F.ptK κ₂) (strP : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₂).obj B₀) (r : b.R),
      (P.app B₀ y).1.1 (Ideal.Quotient.mk _ r) = y.1.1 (Ideal.Quotient.mk _ (σb r)))
    {σ₀ : Λ →+* Λ} (hc : ∀ a, σb (c a) = c (σ₀ a))
    (hpt : ∀ (B₀ : CommRingCat.{0}) (y : (F.ptK κ₂).obj B₀), (ptB.app B₀ (ptA.app B₀ y)).1.2 = (P.app B₀ y).1.2)
    (j : ℕ) (x : CH.H (B.OM (F.cr b ht κ₂) c) j) :
    (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₁) (κ' := κ₂) (RingHom.id b.R) rfl dA ptA strA)
        (RingHom.id Λ) hA).pull j
      ((B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₁) σb rfl dσ ptB strB) σ₀ hc).pull j x) =
    (B.omMor (B.crMor (F := F) (F' := F) (ht := ht) (ht' := ht) (κ := κ₂) (κ' := κ₂) σb rfl dσ P strP) σ₀ hc).pull j x := by sorry
