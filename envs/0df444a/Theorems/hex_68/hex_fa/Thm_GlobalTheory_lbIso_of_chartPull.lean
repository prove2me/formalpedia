-- Prove2me | Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
-- name    : GlobalTheory.lbIso_of_chartPull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:18:13.048141+00:00
-- url     : https://prove2.me/theorems/68fae40b-81d8-45af-a019-dbdd4422b608
-- title:
--   Global Theory: lb Iso of chart Pull
-- statement:
--   The Global Theory construction uses the lb Iso of chart Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L85-L92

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

theorem GlobalTheory.lbIso_of_chartPull {B B' : LB Y} (a : ChartPull B' B (𝟙 Y)) (hB : B.IsLB) : LBIso B' B := by sorry
