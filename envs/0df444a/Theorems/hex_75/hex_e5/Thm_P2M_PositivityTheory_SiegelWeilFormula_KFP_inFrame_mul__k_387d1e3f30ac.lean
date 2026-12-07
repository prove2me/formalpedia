-- Prove2me | Theorems.hex_75.hex_e5.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__k_387d1e3f30ac
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__k_387d1e3f30ac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:07:34.142165+00:00
-- url     : https://prove2.me/theorems/75e5224f-8d87-5da7-b56c-c812fb1bed06
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  k 387d1e3f30ac: P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  k 387d1e3f30ac
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  k 387d1e3f30ac construction uses the P2 M Positivity Theory Siegel Weil Formula KFP in Frame mul  k 387d1e3f30ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKKfpGeoRot.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKKfpGeoRot.lean#L31-L34

import Definitions.hex_68.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoRot
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_ca.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfpGeo
import Definitions.hex_b5.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKKfpGeoRot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__k_387d1e3f30ac (x y : d.G) : inFrame d.b (x * y) = inFrame d.b x * inFrame d.b y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«inFrame_mul'_k» := P2M_PositivityTheory_SiegelWeilFormula_KFP_inFrame_mul__k_387d1e3f30ac
