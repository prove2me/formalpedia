-- Prove2me | Theorems.hex_bf.hex_5a.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_transpose__c7842a2bf35e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_transpose__c7842a2bf35e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:46.091903+00:00
-- url     : https://prove2.me/theorems/bf5ac111-4180-58d8-9a0d-1b0003b22470
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexa inc M transpose  c7842a2bf35e: P2 M Positivity Theory Siegel Weil Formula Ldexa inc M transpose  c7842a2bf35e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexa inc M transpose  c7842a2bf35e construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexa inc M transpose  c7842a2bf35e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L32-L32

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_transpose__c7842a2bf35e {a b : Type} (X : Matrix a b E) : incM F Xᵀ = (incM F X)ᵀ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexa».«incM_transpose'» := P2M_PositivityTheory_SiegelWeilFormula_Ldexa_incM_transpose__c7842a2bf35e
