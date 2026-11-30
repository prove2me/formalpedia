-- Prove2me | Theorems.hex_6c.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:34:02.962194+00:00
-- url     : https://prove2.me/theorems/6c7f22c6-cd91-5884-b69a-56cb79153e1b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System Pullback proof 4482fdd949f5: P2 M Ground Theory Heights  Heights Analytic Limit System Pullback proof 4482fdd949f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System Pullback proof 4482fdd949f5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System Pullback proof 4482fdd949f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Pullback.lean#L136-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Pullback.lean#L136-L214

import Mathlib
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_e6.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Pullback
import Theorems.hex_cf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_compat_chart_63c19b4cc322
import Theorems.hex_6e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_contDiffAt_comp_symm_0d25af8a761a
import Theorems.hex_61.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_proof_8dd34c3fa381
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential HoloMap IsDegreeOff mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ThGe ell errE)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe (compat_chart contDiffAt_comp_symm)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5 (hc2 : C2ConvergencePullback.Statement) : SystemPullback.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«SystemPullback».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
