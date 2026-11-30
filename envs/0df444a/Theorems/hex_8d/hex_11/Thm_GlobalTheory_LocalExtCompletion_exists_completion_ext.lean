-- Prove2me | Theorems.hex_8d.hex_11.Thm_GlobalTheory_LocalExtCompletion_exists_completion_ext
-- name    : GlobalTheory.LocalExtCompletion.exists_completion_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:18:32.359878+00:00
-- url     : https://prove2.me/theorems/8d11b5fd-8de6-5d81-8f98-4a33b4088b11
-- title:
--   Local Ext Completion: exists completion ext
-- statement:
--   The Local Ext Completion construction uses the exists completion ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalEmbeddingsTowerCompatible.lean#L20-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalEmbeddingsTowerCompatible.lean#L20-L67

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_7e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIsoStatement
import Definitions.hex_05.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowOfIsPlaceOverStatement
import Definitions.hex_0f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtensionPowStatement
import Definitions.hex_60.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinpolyIrreducibleLocalEmbeddingStatement
import Definitions.hex_da.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanBasisImageAdicCompletionEqTopStatement
import Definitions.hex_ba.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentCompletionOfIrreducibleMinpolyAStatement
import Definitions.hex_f5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionTraceNormOfBasisImageStatement
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionTraceNormContinuousStatement
import Definitions.hex_f3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueClosureIsoRamifiedExtStatement
import Definitions.hex_27.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingsDifferByDecompositionStatement
import Definitions.hex_74.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingsTowerCompatible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section

theorem GlobalTheory.LocalExtCompletion.exists_completion_ext : ∀ (K L Ω : Type) [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)) (v' : HeightOneSpectrum (𝓞 L)) (h : IsPlaceOver A v) (_ : IsPlaceOver A v'), IsLocalExt L h → ∀ (ι : Ω →ₐ[K] Kbar v) (ι' : Ω →ₐ[L] Kbar v'), IsLocEmb A v ι → IsLocEmb A v' ι' → ∃ (f : v.adicCompletion K →+* v'.adicCompletion L) (b : Kbar v ≃+* Kbar v'), Continuous f ∧ (∀ x, b (algebraMap _ _ x) = algebraMap _ _ (f x)) ∧ (∀ z, b (ι z) = ι' z) ∧ (∀ x : K, f (algebraMap K _ x) = algebraMap L _ (algebraMap K L x)) ∧ (letI := f.toAlgebra; Module.finrank (v.adicCompletion K) (v'.adicCompletion L) = Module.finrank K L ∧ Continuous (Algebra.trace (v.adicCompletion K) (v'.adicCompletion L)) ∧ (∀ z : L, Algebra.trace (v.adicCompletion K) (v'.adicCompletion L) (algebraMap L _ z) = algebraMap K _ (Algebra.trace K L z)) ∧ Continuous (Algebra.norm (v.adicCompletion K) : v'.adicCompletion L → v.adicCompletion K) ∧ ∀ z : L, Algebra.norm (v.adicCompletion K) (algebraMap L (v'.adicCompletion L) z) = algebraMap K _ (Algebra.norm K z)) := by sorry
