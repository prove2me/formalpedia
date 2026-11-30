-- Prove2me | Theorems.hex_bb.hex_db.Thm_GlobalTheory_chartSec_f
-- name    : GlobalTheory.chartSec_f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:19:42.437795+00:00
-- url     : https://prove2.me/theorems/bbdb105a-00f4-4617-bfb5-daa7f5cdaa14
-- title:
--   Global Theory: chart Sec f
-- statement:
--   The Global Theory construction uses the chart Sec f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L24-L25

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}

theorem GlobalTheory.chartSec_f (a : ChartPull A' A h) (s : A.Sec) (i : A'.ι) :
    (chartSec a s).f i = (h.appLE _ _ (a.le i)).hom (s.f (a.idx i)) := by sorry
