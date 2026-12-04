-- Prove2me | Theorems.hex_a7.hex_02.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSplitA_mapStar_mul__2e64379280d9
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSplitA_mapStar_mul__2e64379280d9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:13:31.952874+00:00
-- url     : https://prove2.me/theorems/a702b602-b6ff-53c0-886b-bee954f032d9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSplit A map Star mul  2e64379280d9: P2 M Positivity Theory Siegel Weil Formula KSplit A map Star mul  2e64379280d9
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSplit A map Star mul  2e64379280d9 construction uses the P2 M Positivity Theory Siegel Weil Formula KSplit A map Star mul  2e64379280d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/GIinvA.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/GIinvA.lean#L74-L77

import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_84.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_ActUDiagMonomial
import Definitions.hex_51.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_GIinvA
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.KSplit
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSplitA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KSplitA_mapStar_mul__2e64379280d9 {p q r : Type} [Fintype q] (A : Matrix p q ℂ) (B : Matrix q r ℂ) :
    (A * B).map star = A.map star * B.map star := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSplitA».«mapStar_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KSplitA_mapStar_mul__2e64379280d9
