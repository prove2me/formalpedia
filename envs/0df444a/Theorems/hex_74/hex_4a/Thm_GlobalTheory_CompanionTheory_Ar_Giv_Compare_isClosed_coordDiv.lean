-- Prove2me | Theorems.hex_74.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_isClosed_coordDiv
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Compare.isClosed_coordDiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:03.097134+00:00
-- url     : https://prove2.me/theorems/744ad045-34a3-5ecd-9e16-928f92f0da67
-- title:
--   Compare: is Closed coord Div
-- statement:
--   The Compare construction uses the is Closed coord Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L31-L36

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling

theorem GlobalTheory.CompanionTheory.Ar.Giv.Compare.isClosed_coordDiv {D : ℕ} (S : Finset (Fin D)) :
    IsClosed (ReciprocityTheory.AnForm.A.coordDiv S) := by sorry
