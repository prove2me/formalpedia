-- Prove2me | Theorems.hex_7e.hex_69.Thm_GlobalTheory_TwV_ChartSucc_castSt_ofStepIn_chart
-- name    : GlobalTheory.TwV.ChartSucc.castSt_ofStepIn_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T21:46:25.951482+00:00
-- url     : https://prove2.me/theorems/7e69e77a-34d9-52f1-a23e-1bc8375bf708
-- title:
--   Chart Succ: cast St of Step In chart
-- statement:
--   The Chart Succ construction uses the cast St of Step In chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleChartSuccEqComponentChart.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleChartSuccEqComponentChart.lean#L11-L18

import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleChartSuccEqComponentChart
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.ChartSucc

theorem GlobalTheory.TwV.ChartSucc.castSt_ofStepIn_chart {D : D7} {u : D.what₂.Word} {C C' : ColumnChain D.R D.what₂.Tau (D.hcW u)} (h : C = C') {i : ℕ} {hi : i ≤ D.R.m}
    {A : ColumnsAtT D.R C} {P : PeriodMap D.R C} {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
    {p : ℕ} {G : GAtP p} (S : StepIn M i hi G) (St : GlobalTheory.TwU.StepCharts C' i hi) (hSt : St = castSt h (GlobalTheory.TwU.StepCharts.ofStepIn S))
    (c : C.cls i) (c' : C'.cls i) (hc' : c' = castCls h i c) (β : S.Ch) (hβ : S.chOf c = β) :
    St.T = S.T ∧ (St.K (St.chOf c')).lev.Lb = (S.K β).lev.Lb ∧ (St.K (St.chOf c')).lev.U = (S.K β).lev.U ∧
      (St.K (St.chOf c')).lev.Uloc = (S.K β).lev.Uloc ∧ ∀ hc : S.chOf c = β, St.y c' = (S.K β).y ⟨c, hc⟩ := by sorry
