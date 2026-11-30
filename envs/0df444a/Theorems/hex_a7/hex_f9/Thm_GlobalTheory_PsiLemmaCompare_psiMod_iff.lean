-- Prove2me | Theorems.hex_a7.hex_f9.Thm_GlobalTheory_PsiLemmaCompare_psiMod_iff
-- name    : GlobalTheory.PsiLemmaCompare.psiMod_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:53.59416+00:00
-- url     : https://prove2.me/theorems/a7f9b29c-4025-51ea-ae1e-50fef3cb3590
-- title:
--   Psi Lemma Compare: psi Mod iff
-- statement:
--   The Psi Lemma Compare construction uses the psi Mod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L353-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L353-L360

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]

theorem GlobalTheory.PsiLemmaCompare.psiMod_iff {l : ℕ} (R : RingPG k l) (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) (hψ : FrobeniusBinomialReduction.PsiRing R ψ)
    (f g₀ g Ψ : V →ₗ[k] V) :
    OnePlusPowerCharacters.PsiMod l ψ f g₀ g Ψ ↔
      (∀ a x, Ψ (a • f x) = ψ a • x) ∧ (∀ x, Ψ (g x) = g₀ (Ψ x)) ∧
        ∀ M₀ : Submodule k⟦X⟧ V, IsLat M₀ → CondC g₀ M₀ → FrobeniusBinomialReduction.PsiShift l g Ψ (pull f M₀) := by sorry
