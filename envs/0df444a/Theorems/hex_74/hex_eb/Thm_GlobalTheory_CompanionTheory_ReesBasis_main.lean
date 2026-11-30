-- Prove2me | Theorems.hex_74.hex_eb.Thm_GlobalTheory_CompanionTheory_ReesBasis_main
-- name    : GlobalTheory.CompanionTheory.ReesBasis.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:52.522915+00:00
-- url     : https://prove2.me/theorems/74ebd5fc-472c-5533-960d-3de0a7ff0fb1
-- title:
--   Rees Basis: main
-- statement:
--   The Rees Basis construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordMem.lean#L252-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordMem.lean#L252-L308

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)

theorem GlobalTheory.CompanionTheory.ReesBasis.main : ∀ {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F) {d : ℕ} (ι₁ ι₂ : SingleObj (Gam d) ⥤ C) (θ : ι₁ ⟶ ι₂) {ι : Type} (a₀ : ι) (e : (ι →₀ F.obj (ι₁.obj (SingleObj.star _))) ≃ₗ[Λ] F.obj (ι₂.obj (SingleObj.star _))) (χ : Gam d → ι → Λ), (∀ m, e (Finsupp.single a₀ m) = (F.map (θ.app _)).hom m) → (∀ (g : Gam d) a m, (F.map (ι₂.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom (e (Finsupp.single a m)) = e (Finsupp.single a (χ g a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom m))) → (∀ g, χ g a₀ = 1) → (∀ r z, e z ∈ (Φ.S r).S _ ↔ ∀ a, z a ∈ (Φ.S r).S _) → (∀ a, a ≠ a₀ → ∃ k : Fin d, (∀ x, χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom x = x → Φ.μ • x = 0) ∧ ∀ r, ∀ x ∈ (Φ.S r).S _, ∃ y ∈ (Φ.S (r + 1)).S _, χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom y - y = Φ.μ • x) → Nonempty (NI (X : ℤ[X]) (Functor.whiskerRight θ Φ.rees)) := by sorry
