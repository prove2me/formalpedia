-- Prove2me | Theorems.hex_88.hex_36.Thm_GlobalTheory_RealWeilF_CMChart_compF_eq
-- name    : GlobalTheory.RealWeilF.CMChart.compF_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:10:01.686698+00:00
-- url     : https://prove2.me/theorems/88367b41-52a1-5a1f-9347-6f6fdfcb2455
-- title:
--   CMChart: comp F eq
-- statement:
--   The CMChart construction uses the comp F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBase.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBase.lean#L21-L24

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.CMChart
open Formalism.L2.Fam.ThC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealWeilF.CMChart.compF_eq [IsTotallyReal F] (τ : E →+* ℂ) (w : InfinitePlace F) (h : plF (F := F) τ = w) (a : Ainf F) :
    compF (F := F) τ a = (rc w (a w) : ℝ) := by sorry
