-- Prove2me | Theorems.hex_84.hex_28.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_sqrt
-- name    : PositivityTheory.Xgp.c_bm_exists_period.exists_sqrt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:31:11.056678+00:00
-- url     : https://prove2.me/theorems/84289f67-ed23-4805-a26d-774804415415
-- title:
--   c bm exists period: exists sqrt
-- statement:
--   The c bm exists period construction uses the exists sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodMatrix.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodMatrix.lean#L13-L22

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_f6.hex_26.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PeriodGramConj
import Definitions.hex_6c.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenDet
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open scoped MatrixOrder

theorem PositivityTheory.Xgp.c_bm_exists_period.exists_sqrt {m : Type} [Fintype m] [DecidableEq m] {G : Matrix m m ℂ} (h : G.PosDef) :
    ∃ R : Matrix m m ℂ, G = Rᴴ * R ∧ R.det ≠ 0 := by sorry
