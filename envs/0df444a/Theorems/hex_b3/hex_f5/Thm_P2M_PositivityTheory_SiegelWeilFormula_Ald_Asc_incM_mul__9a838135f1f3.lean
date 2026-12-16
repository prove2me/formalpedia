-- Prove2me | Theorems.hex_b3.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_Asc_incM_mul__9a838135f1f3
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_Asc_incM_mul__9a838135f1f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:47:43.045012+00:00
-- url     : https://prove2.me/theorems/b3f5c222-8c7f-5fa1-a40b-0ea1ecc01f83
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald Asc inc M mul  9a838135f1f3: P2 M Positivity Theory Siegel Weil Formula Ald Asc inc M mul  9a838135f1f3
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald Asc inc M mul  9a838135f1f3 construction uses the P2 M Positivity Theory Siegel Weil Formula Ald Asc inc M mul  9a838135f1f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/DiagonalColumnInclusion/IncMDiagCols.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/DiagonalColumnInclusion/IncMDiagCols.lean#L17-L18

import Definitions.hex_ba.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInv
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinateChangeRealisedWithDoubleStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_bb.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_DiagonalColumnInclusion_IncMDiagCols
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.Asc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_Asc_incM_mul__9a838135f1f3 {a b c : Type} [Fintype b] (A : Matrix a b E) (B : Matrix b c E) :
    incM F (A * B) = incM F A * incM F B := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«Asc».«incM_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Ald_Asc_incM_mul__9a838135f1f3
