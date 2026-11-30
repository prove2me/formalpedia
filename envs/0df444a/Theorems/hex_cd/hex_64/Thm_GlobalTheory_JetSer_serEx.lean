-- Prove2me | Theorems.hex_cd.hex_64.Thm_GlobalTheory_JetSer_serEx
-- name    : GlobalTheory.JetSer.serEx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T17:41:39.748806+00:00
-- url     : https://prove2.me/theorems/cd64f3db-b37a-4f7c-aaac-80db30ed78ef
-- title:
--   Jet Ser: ser Ex
-- statement:
--   The Jet Ser construction uses the ser Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExUniqueSer.lean#L87-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExUniqueSer.lean#L87-L110

import Mathlib
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_TwoChartSt
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_12.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExUniqueSer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetSer

theorem GlobalTheory.JetSer.serEx : JetAlgSt → RepSt → SerSt → SerExSt := by sorry
