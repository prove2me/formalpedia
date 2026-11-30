-- Prove2me | Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
-- name    : GlobalTheory.lbIso_lbPow_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:26:31.666584+00:00
-- url     : https://prove2.me/theorems/97b0d372-1028-515f-ad4b-e1c8e20e856d
-- title:
--   Global Theory: lb Iso lb Pow pull
-- statement:
--   The Global Theory construction uses the lb Iso lb Pow pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L429-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L429-L442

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
variable {L : LB X} {m n : ℕ}

theorem GlobalTheory.lbIso_lbPow_pull (hL : L.IsLB) (f : Y ⟶ X) (n : ℕ) : LBIso (lbPow (L.pull f) n) ((lbPow L n).pull f) := by sorry
