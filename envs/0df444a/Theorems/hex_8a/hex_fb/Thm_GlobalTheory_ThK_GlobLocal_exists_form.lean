-- Prove2me | Theorems.hex_8a.hex_fb.Thm_GlobalTheory_ThK_GlobLocal_exists_form
-- name    : GlobalTheory.ThK.GlobLocal.exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:35:59.491916+00:00
-- url     : https://prove2.me/theorems/8afb658f-4e13-5ee6-8dbe-8aa5c34a6f7f
-- title:
--   Glob Local: exists form
-- statement:
--   The Glob Local construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedOrbitalIntegralAsymptoticBound.lean#L53-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedOrbitalIntegralAsymptoticBound.lean#L53-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_c6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsInvariantSubspace
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwinersStatement
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_21.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplitStatement
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHypPlaneSplitStatement
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_0e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedOrbitalIntegralAsymptoticBound
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_7a.hex_16.Thm_GlobalTheory_BesselMapOne_exists_form
import Theorems.hex_9f.hex_c2.Thm_GlobalTheory_DblDiagForm_exists_form
import Theorems.hex_a2.hex_f4.Thm_GlobalTheory_HalfCoinv_exists_form
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a7.hex_61.Thm_GlobalTheory_SimilarTranspose_exists_form
import Theorems.hex_26.hex_8c.Thm_GlobalTheory_ThetaMeanSquareForm_exists_form
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_VolHeckeCompare_exists_form
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GlobLocal
variable {M A S Y : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup A] [Module ℂ A] [AddCommGroup S] [Module ℂ S]
  [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.ThK.GlobLocal.exists_form (N : Submodule ℂ M) (sch : Submodule ℂ A) (s : Submodule ℂ S) (t : Submodule ℂ Y) (L : M → A → ℂ)
    (add₁ : ∀ x ∈ N, ∀ y ∈ N, ∀ a ∈ sch, L (x + y) a = L x a + L y a)
    (smul₁ : ∀ (c : ℂ) x a, L (c • x) a = c * L x a)
    (add₂ : ∀ x ∈ N, ∀ a ∈ sch, ∀ b ∈ sch, L x (a + b) = L x a + L x b)
    (smul₂ : ∀ (c : ℂ) x a, L x (c • a) = starRingEnd ℂ c * L x a)
    (ι : S →ₗ[ℂ] Y) (hι : Set.BijOn ι (s : Set S) (t : Set Y)) (T : S →ₗ[ℂ] M) (hT : ∀ φ ∈ s, T φ ∈ N)
    (U : S →ₗ[ℂ] A) (hU : ∀ φ ∈ s, U φ ∈ sch) :
    ∃ Bf : t →ₗ[ℂ] t →ₗ⋆[ℂ] ℂ, ∀ φ ∈ s, ∀ φ' ∈ s, ∀ Ψ Ψ' : t, Ψ.1 = ι φ → Ψ'.1 = ι φ' → Bf Ψ Ψ' = L (T φ) (U φ') := by sorry
