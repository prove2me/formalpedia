-- Prove2me | Theorems.hex_4b.hex_75.Thm_GlobalTheory_lbIso_lbPow
-- name    : GlobalTheory.lbIso_lbPow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:25:12.428055+00:00
-- url     : https://prove2.me/theorems/4b755ba6-56ab-52d4-b1d1-4fb44cc7e3b4
-- title:
--   Global Theory: lb Iso lb Pow
-- statement:
--   The Global Theory construction uses the lb Iso lb Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L485-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L485-L492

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

theorem GlobalTheory.lbIso_lbPow {M : LB X} (H : LBIso L M) (n : ℕ) : LBIso (lbPow L n) (lbPow M n) := by sorry
