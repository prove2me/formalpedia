-- Prove2me | Theorems.hex_87.hex_f4.Thm_PositivityTheory_ThKW_DblSchur_continuous_glue
-- name    : PositivityTheory.ThKW.DblSchur.continuous_glue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:00.082721+00:00
-- url     : https://prove2.me/theorems/87f4334d-d2d3-5093-81e1-5cc638de8fae
-- title:
--   Dbl Schur: continuous glue
-- statement:
--   The Dbl Schur construction uses the continuous glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilDatumDoubleSpaceActsUnitScalarSeesawCM.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilDatumDoubleSpaceActsUnitScalarSeesawCM.lean#L40-L47

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
import Definitions.hex_24.hex_f6.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHFNegNeg
import Definitions.hex_9e.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix ComplexConjugate Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.DblSchur
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.DblTargetDelta PositivityTheory.ThKW.Dbl GlobalTheory.ThetaSchurF
open GlobalTheory.WeilSchrodinger.DblTargetF (dblG)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}

theorem PositivityTheory.ThKW.DblSchur.continuous_glue : Continuous fun p : WOF F E nS nT × WOF F E nS nT => (glue p.1 p.2 : WOF F E nS (nT + nT)) := by sorry
