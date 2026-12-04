-- Prove2me | Theorems.hex_86.hex_a3.Thm_GlobalTheory_AdaptedPlaneIdeal_exists_val_eq_one
-- name    : GlobalTheory.AdaptedPlaneIdeal.exists_val_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:45.180575+00:00
-- url     : https://prove2.me/theorems/86a3877c-d0f6-5d7e-a265-b00f19c08540
-- title:
--   Adapted Plane Ideal: exists val eq one
-- statement:
--   The Adapted Plane Ideal construction uses the exists val eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L111-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L111-L141

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_28.hex_99.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipA
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
open GlobalTheory GlobalTheory.AdaptedPlaneIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.AdaptedPlaneIdeal.exists_val_eq_one {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} (τ : E →ₐ[F] Fv F v)
    {x₀ y₀ : Fin n → E} (hA : (fun i => τ (x₀ i)) ∈ splitLat τ L)
    (hB : ∀ c : Fv F v, (c • fun i => τ (x₀ i)) ∈ splitLat τ L → c ∈ v.adicCompletionIntegers F)
    (hxy : form σ J x₀ y₀ = 1) (hC : ∀ l ∈ L, form σ J l y₀ • x₀ ∈ L) :
    ∃ s, s • x₀ ∈ L ∧ (splitPrime τ).valuation E s = 1 := by sorry
