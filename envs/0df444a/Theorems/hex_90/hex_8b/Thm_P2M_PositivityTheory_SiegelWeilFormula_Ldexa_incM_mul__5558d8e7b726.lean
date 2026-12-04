-- Prove2me | Theorems.hex_90.hex_8b.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_mul__5558d8e7b726
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_mul__5558d8e7b726
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:44:29.283486+00:00
-- url     : https://prove2.me/theorems/908bc1e2-bb66-5c31-842f-c76f31c3ceab
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexa inc M mul  5558d8e7b726: P2 M Positivity Theory Siegel Weil Formula Ldexa inc M mul  5558d8e7b726
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexa inc M mul  5558d8e7b726 construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexa inc M mul  5558d8e7b726 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L29-L30

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_AdelicCoordinatesEvalZeroFormMemAdmissible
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option linter.unusedSectionVars false

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_mul__5558d8e7b726 {a b c : Type} [Fintype b] (X : Matrix a b E) (Y : Matrix b c E) :
    incM F (X * Y) = incM F X * incM F Y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexa».«incM_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_mul__5558d8e7b726
