-- Prove2me | Theorems.hex_70.hex_82.Thm_GlobalTheory_ChooseForms_core
-- name    : GlobalTheory.ChooseForms.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:20:08.419341+00:00
-- url     : https://prove2.me/theorems/708259af-753c-5b77-891b-a6dfa0d706ec
-- title:
--   Choose Forms: core
-- statement:
--   The Choose Forms construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L133-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L133-L191

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {K : Type} [Field K] [TopologicalSpace K] [DiscreteTopology K] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {r : ℕ}
variable {ρ : Representation K Γ (Fin r → K)}
variable {ρ' : Representation K Γ (Fin r → K)} (cj : Γ →* Γ) (hcj : Continuous cj) (ε : Γ → K)
  (hε : ∀ g v w, ρ g v ⬝ᵥ ρ' g w = ε g * (v ⬝ᵥ w)) (hεc : ∀ g, ε (cj g) = ε g)
  (L : Subgroup Γ) (ho : IsOpen (L : Set Γ)) (hn : L.Normal) (hc : ∀ g ∈ L, cj g ∈ L)
  (hL : ∀ g ∈ L, ρ g = 1) (hL' : ∀ g ∈ L, ρ' g = 1)
omit [IsTopologicalGroup Γ]
include hcj hε hεc ho hn hc hL hL'

theorem GlobalTheory.ChooseForms.core {n n' : ℕ} (x : Fin n → Z1 ρ) (y : Fin n' → Z1 ρ') (w : Fin n → Fin n' → K)
    (hw : ∀ c : Fin n → Fin n' → K, (∀ h ∈ L, ∑ a, ∑ b, c a b * fm cj (x a) (y b) h = 0) → ∑ a, ∑ b, c a b * w a b = 0) :
    ∃ (h : Fin (n * n') → Γ) (U : Subgroup Γ), (∀ a, h a ∈ L) ∧ IsOpen (U : Set Γ) ∧ U.Normal ∧
      ∀ (R : ℕ) (φ : Fin R → Γ), (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) →
        ∃ c : Fin R → K, ∀ (x₀ : Z1 ρ) (y₀ : Z1 ρ') (α : Fin n → K) (β : Fin n' → K),
          (Submodule.Quotient.mk x₀ : H1 ρ) = ∑ a, α a • (Submodule.Quotient.mk (x a) : H1 ρ) →
          (Submodule.Quotient.mk y₀ : H1 ρ') = ∑ a, β a • (Submodule.Quotient.mk (y a) : H1 ρ') →
          ∑ b, c b * fm cj x₀ y₀ (φ b) = ∑ a, ∑ b, α a * β b * w a b := by sorry
