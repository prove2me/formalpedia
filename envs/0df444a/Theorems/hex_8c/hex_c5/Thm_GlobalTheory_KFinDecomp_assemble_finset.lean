-- Prove2me | Theorems.hex_8c.hex_c5.Thm_GlobalTheory_KFinDecomp_assemble_finset
-- name    : GlobalTheory.KFinDecomp.assemble_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:55:39.667773+00:00
-- url     : https://prove2.me/theorems/8cc55afd-45f9-5dbb-b1b2-7498901abd90
-- title:
--   KFin Decomp: assemble finset
-- statement:
--   The KFin Decomp construction uses the assemble finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KFiniteDecompositionAssembleRealPlaces.lean#L36-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KFiniteDecompositionAssembleRealPlaces.lean#L36-L126

import Mathlib
import Definitions.hex_8e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DecompAtZero
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobZeroNeTop
import Definitions.hex_ac.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKModuleMapCuspFormsExtendsMultiplicitySpace
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_35.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSmoothVectorsDiscreteSeriesModelIffStatement
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_32.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFinAtZero
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteDecompositionAssembleRealPlaces
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.Grow GlobalTheory.Size
open Classical
noncomputable section
open GlobalTheory GlobalTheory.KFinDecomp

theorem GlobalTheory.KFinDecomp.assemble_finset {ι : Type} [DecidableEq ι] {U : ι → Type} [∀ τ, AddCommGroup (U τ)] [∀ τ, Module ℂ (U τ)]
    {E : Type} [AddCommGroup E] [Module ℂ E] (𝒞 : Set E) (Ty : ι → E → Prop)
    (R : ∀ τ, U τ → U τ → (E → E) → Prop) (m : ι → ℕ) (a : ∀ τ, Fin (m τ) → U τ)
    (A : ∀ τ, Fin (m τ) → U τ → E → E)
    (hadd : ∀ τ j u, ∀ f ∈ 𝒞, ∀ f' ∈ 𝒞, A τ j u (f + f') = A τ j u f + A τ j u f')
    (hsmul : ∀ τ j u (c : ℂ), ∀ f ∈ 𝒞, A τ j u (c • f) = c • A τ j u f)
    (hmaps : ∀ τ j u, ∀ f ∈ 𝒞, A τ j u f ∈ 𝒞)
    (hkeep : ∀ τ j u τ', τ' ≠ τ → ∀ f ∈ 𝒞, Ty τ' f → Ty τ' (A τ j u f))
    (hcomm : ∀ τ j u τ', τ' ≠ τ → ∀ x y Φ, R τ' x y Φ → ∀ f ∈ 𝒞, A τ j u (Φ f) = Φ (A τ j u f))
    (hadd' : ∀ τ j, ∀ f ∈ 𝒞, ∀ u u', A τ j (u + u') f = A τ j u f + A τ j u' f)
    (hsmul' : ∀ τ j, ∀ f ∈ 𝒞, ∀ (c : ℂ) u, A τ j (c • u) f = c • A τ j u f)
    (hR : ∀ τ j, ∀ f ∈ 𝒞, ∀ u w Φ, R τ u w Φ → A τ j w f = Φ (A τ j u f))
    (hsum : ∀ τ, ∀ f ∈ 𝒞, Ty τ f → f = ∑ j, A τ j (a τ j) f)
    (ψ : E) (hψ : ψ ∈ 𝒞) (hTy : ∀ τ, Ty τ ψ) (s : Finset ι) :
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → (∀ τ, U τ) → E) (u : κ → ∀ τ, U τ),
      (∀ k v, T k v ∈ 𝒞) ∧ (∀ k v, ∀ τ ∉ s, Ty τ (T k v)) ∧
      (∀ k v, ∀ τ ∉ s, ∀ w, T k (Function.update v τ w) = T k v) ∧
      (∀ k v, ∀ τ ∈ s, ∀ x y, T k (Function.update v τ (x + y)) =
        T k (Function.update v τ x) + T k (Function.update v τ y)) ∧
      (∀ k v, ∀ τ ∈ s, ∀ (c : ℂ) x, T k (Function.update v τ (c • x)) = c • T k (Function.update v τ x)) ∧
      (∀ k v, ∀ τ ∈ s, ∀ w Φ, R τ (v τ) w Φ → T k (Function.update v τ w) = Φ (T k v)) ∧
      ψ = ∑ k, T k (u k) := by sorry
