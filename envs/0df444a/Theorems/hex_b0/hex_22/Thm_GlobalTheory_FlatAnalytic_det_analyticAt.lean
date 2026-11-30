-- Prove2me | Theorems.hex_b0.hex_22.Thm_GlobalTheory_FlatAnalytic_det_analyticAt
-- name    : GlobalTheory.FlatAnalytic.det_analyticAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:54.585799+00:00
-- url     : https://prove2.me/theorems/b022997d-80fc-49e3-b1b5-dc2f68a32416
-- title:
--   Flat Analytic: det analytic At
-- statement:
--   The Flat Analytic construction uses the det analytic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFlatMapRealAnalytic.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFlatMapRealAnalytic.lean#L12-L15

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatAnalytic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem GlobalTheory.FlatAnalytic.det_analyticAt {n : Type} [Fintype n] [DecidableEq n] {F : X → Matrix n n ℝ} {x : X}
    (hF : ∀ i j, AnalyticAt ℝ (fun y => F y i j) x) : AnalyticAt ℝ (fun y => (F y).det) x := by sorry
