-- Prove2me | Theorems.hex_59.hex_9f.Thm_GlobalTheory_CompanionTheory_DefiniteForm_sigR_includeLeft
-- name    : GlobalTheory.CompanionTheory.DefiniteForm.sigR_includeLeft
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:15:20.395499+00:00
-- url     : https://prove2.me/theorems/599f1e69-5076-5c97-a10e-dd4783c81cea
-- title:
--   Definite Form: sig R include Left
-- statement:
--   The Definite Form construction uses the sig R include Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean#L114-L117

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalUnitaryGroupIsoConjIsometry
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
import Definitions.hex_a9.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatement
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
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.DefiniteForm.sigR_includeLeft (x : R) :
    sigR R σ (Algebra.TensorProduct.includeLeft (S := F) (R := F) (A := R) (B := E) x) =
      Algebra.TensorProduct.includeLeft (S := F) (R := F) (A := R) (B := E) x := by sorry
