-- Prove2me | Theorems.hex_c3.hex_a8.Thm_GlobalTheory_ThK_MidJacGlobal_smul_extH_sub_one
-- name    : GlobalTheory.ThK.MidJacGlobal.smul_extH_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:43:54.242089+00:00
-- url     : https://prove2.me/theorems/c3a8e77b-60b6-50be-bfbd-38bcf323bf07
-- title:
--   Mid Jac Global: smul ext H sub one
-- statement:
--   The Mid Jac Global construction uses the smul ext H sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataWittFrameDecomp.lean#L61-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataWittFrameDecomp.lean#L61-L82

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_bd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalLanglandsUnitaryStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_fd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupWPairVWStatement
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVPairVWStatement
import Definitions.hex_51.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinear
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_02.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnifStatement
import Definitions.hex_89.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientRestrictionStatement
import Definitions.hex_87.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetInducedTwistStatement
import Definitions.hex_b1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetFieldIsoTransportStatement
import Definitions.hex_bc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KpImpliesCuspidalSpectrumGLStatement
import Definitions.hex_19.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansionStatement
import Definitions.hex_47.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameDecomp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
  GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJacGlobal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.ThK.MidJacGlobal.smul_extH_sub_one {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {R R' R'' : Type} [CommRing R] [Algebra F R] [CommRing R']
    [Algebra F R'] [CommRing R''] [Algebra F R''] (j : R →ₗ[F] R') (hj : ∀ a b, j (a * b) = j a * j b) (j' : R' →ₗ[F] R'')
    (hj' : ∀ a b, j' (a * b) = j' a * j' b) (u : R'') (hu : ∀ b, u * j' (j b) = 0) (x : HA R σ J) :
    u • ((HA.mat R'' σ J (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.extH σ J j' hj' (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.extH σ J j hj x))).1 - 1) = 0 := by sorry
