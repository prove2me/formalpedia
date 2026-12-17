-- Prove2me | Theorems.hex_63.hex_fc.Thm_GlobalTheory_GradedLines_vertForm_pos
-- name    : GlobalTheory.GradedLines.vertForm_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:05:40.602022+00:00
-- url     : https://prove2.me/theorems/63fc78f9-ee68-506d-9b15-d7f1fc395c6e
-- title:
--   Graded Lines: vert Form pos
-- statement:
--   The Graded Lines construction uses the vert Form pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionStatementHolds.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionStatementHolds.lean#L56-L67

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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.GradedLines.vertForm_pos (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (e : E → Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℝ} (h : StrictAnti lam) (y ξ : E)
    (hne : ∃ i l, i < l ∧ thetaOneZero H π e y ξ l i ≠ 0) :
    0 < diagVal (vertForm H π e lam y) ξ := by sorry
