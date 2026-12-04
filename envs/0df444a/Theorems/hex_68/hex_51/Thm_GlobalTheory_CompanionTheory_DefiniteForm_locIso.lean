-- Prove2me | Theorems.hex_68.hex_51.Thm_GlobalTheory_CompanionTheory_DefiniteForm_locIso
-- name    : GlobalTheory.CompanionTheory.DefiniteForm.locIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:14:25.529591+00:00
-- url     : https://prove2.me/theorems/6851d7cf-8efb-5ee7-bcb3-8535fc07272f
-- title:
--   Definite Form: loc Iso
-- statement:
--   The Definite Form construction uses the loc Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean#L130-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean#L130-L202

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalUnitaryGroupIsoConjIsometry
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
import Definitions.hex_a9.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteForm
open CompanionTheory.Rg.Fl

theorem GlobalTheory.CompanionTheory.DefiniteForm.locIso {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hinv : ∀ x, σ (σ x) = x) {n : ℕ} (J P : Matrix (Fin n) (Fin n) E) (hP : P.det ≠ 0) (a e : Fin n → F)
    (hPd : Pᵀ * J * P.map σ = diagonal fun i => algebraMap F E (a i)) (v : HeightOneSpectrum (𝓞 F))
    (c : Fin n → Fv F v) (hc0 : ∀ i, c i ≠ 0)
    (hc : ∀ i, c i * c i * algebraMap F (Fv F v) (a i) = algebraMap F (Fv F v) (e i)) :
    Nonempty (GlobalTheory.AdelicU.GLoc σ J v ≃ₜ* GlobalTheory.AdelicU.GLoc σ (diagonal fun i => algebraMap F E (e i)) v) := by sorry
