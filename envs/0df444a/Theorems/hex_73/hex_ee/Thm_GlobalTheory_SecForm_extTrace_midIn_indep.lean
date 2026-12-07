-- Prove2me | Theorems.hex_73.hex_ee.Thm_GlobalTheory_SecForm_extTrace_midIn_indep
-- name    : GlobalTheory.SecForm.extTrace_midIn_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:43.894698+00:00
-- url     : https://prove2.me/theorems/73ee14d5-ffbf-540a-bd6d-a70c03f5c8e5
-- title:
--   Sec Form: ext Trace mid In indep
-- statement:
--   The Sec Form construction uses the ext Trace mid In indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceChartIndep.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceChartIndep.lean#L16-L34

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm

theorem GlobalTheory.SecForm.extTrace_midIn_indep {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n} (T : HermSeq A 1 1)
    (a b : T.κ) (i : A.ι) {v : V n} (hv : v ∈ chartSet T a i ∩ chartSet T b i) :
    extTrace (midIn T a i) v = extTrace (midIn T b i) v := by sorry
