-- Prove2me | Theorems.hex_4d.hex_6d.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__68e7b91eb3a2
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__68e7b91eb3a2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:20.153904+00:00
-- url     : https://prove2.me/theorems/4d6d17b1-1cfc-56c0-be6d-e0571c1aa5c9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  68e7b91eb3a2: P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  68e7b91eb3a2
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  68e7b91eb3a2 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  68e7b91eb3a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoRot.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoRot.lean#L37-L40

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_68.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoRot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__68e7b91eb3a2 (x y : d.G) : inFrame d.b (x * y) = inFrame d.b x * inFrame d.b y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«inFrame_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__68e7b91eb3a2
