-- Prove2me | Theorems.hex_be.hex_35.Thm_GlobalTheory_lbIso_lbPow_finPow
-- name    : GlobalTheory.lbIso_lbPow_finPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:14.803008+00:00
-- url     : https://prove2.me/theorems/be35f536-96bf-465f-acfa-128112ac4e6e
-- title:
--   Global Theory: lb Iso lb Pow fin Pow
-- statement:
--   The Global Theory construction uses the lb Iso lb Pow fin Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L444-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L444-L445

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

theorem GlobalTheory.lbIso_lbPow_finPow (hL : L.IsLB) (f : Y ⟶ X) (n : ℕ) :
    LBIso (lbPow (L.pull f) n) (LB.LinComb L (K := Fin n) (fun _ => f) (fun _ => 1)) := by sorry
