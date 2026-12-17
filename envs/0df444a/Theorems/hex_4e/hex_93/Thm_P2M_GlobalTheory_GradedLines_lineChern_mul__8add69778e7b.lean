-- Prove2me | Theorems.hex_4e.hex_93.Thm_P2M_GlobalTheory_GradedLines_lineChern_mul__8add69778e7b
-- name    : P2M_GlobalTheory_GradedLines_lineChern_mul__8add69778e7b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:38:56.038239+00:00
-- url     : https://prove2.me/theorems/4e93b9e0-e182-503f-aabe-c491ab97ec12
-- title:
--   P2 M Global Theory Graded Lines line Chern mul  8add69778e7b: P2 M Global Theory Graded Lines line Chern mul  8add69778e7b
-- statement:
--   The P2 M Global Theory Graded Lines line Chern mul  8add69778e7b construction uses the P2 M Global Theory Graded Lines line Chern mul  8add69778e7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionStatementHolds.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionStatementHolds.lean#L71-L76

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatementStatement
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneSkewConjStatement
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanishStatement
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormulaStatement
import Definitions.hex_ed.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormulaStatement
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvatureStatement
import Definitions.hex_2d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagWeightGramCurvatureStatement
import Definitions.hex_d0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVanishOnFiberTangentStatement
import Definitions.hex_b6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExistsStatement
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSumStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositiveStatement
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvatureStatement
import Definitions.hex_4c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLines

theorem P2M_GlobalTheory_GradedLines_lineChern_mul__8add69778e7b {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (f g : E → ℝ) (y : E) (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (hf0 : 0 < f y) (hg0 : 0 < g y) (ξ η : E) :
    lineChern (fun x => f x * g x) y ξ η = lineChern f y ξ η + lineChern g y ξ η := by sorry

alias «GlobalTheory».«GradedLines».«lineChern_mul'» := P2M_GlobalTheory_GradedLines_lineChern_mul__8add69778e7b
