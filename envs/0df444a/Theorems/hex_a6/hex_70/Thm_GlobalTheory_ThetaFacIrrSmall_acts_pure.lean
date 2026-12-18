-- Prove2me | Theorems.hex_a6.hex_70.Thm_GlobalTheory_ThetaFacIrrSmall_acts_pure
-- name    : GlobalTheory.ThetaFacIrrSmall.acts_pure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T05:19:00.172276+00:00
-- url     : https://prove2.me/theorems/a67073a7-8d27-510d-8d71-1951e81f0ae0
-- title:
--   Theta Fac Irr Small: acts pure
-- statement:
--   The Theta Fac Irr Small construction uses the acts pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleAdaptedEigen.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleAdaptedEigen.lean#L99-L103

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_0d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFactorization
import Definitions.hex_0f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearQuotientFactorization
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutside
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
import Definitions.hex_52.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingArchimedean
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_82.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtensionStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_ad.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPolynomialLinesInvarianceStatement
import Definitions.hex_fc.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaLiftCuspIntegralStatement
import Definitions.hex_75.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLowPartIdentityStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityRealStatement
import Definitions.hex_7a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityFiniteStatement
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerMemSpanStatement
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedEigen
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_d4.hex_4a.Thm_GlobalTheory_ArchPureAct_acts_pure
import Theorems.hex_96.hex_27.Thm_GlobalTheory_ThKDataStab_acts_pure
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_ThK_LocalOps_acts_pure
import Theorems.hex_d2.hex_e5.Thm_GlobalTheory_ThetaFacInf_Fib_acts_pure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.ThetaFacIrrSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThetaFacIrrSmall.acts_pure {κ : Type} [Fintype κ] {T : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ} {f f₁ : SInf F κ}
    (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) (hSB : ∀ v, φ v ∈ SB (κ → Fv F v))
    (hstd : ∀ᶠ v in Filter.cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (h : Acts (evI F) T f f₁) : T (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₁ φ := by sorry
