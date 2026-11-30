-- Prove2me | Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
-- name    : GlobalTheory.powFn_powSecMk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:16:11.620996+00:00
-- url     : https://prove2.me/theorems/6c2a5052-6383-4666-a183-bc707952da1d
-- title:
--   Global Theory: pow Fn pow Sec Mk
-- statement:
--   The Global Theory construction uses the pow Fn pow Sec Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L278-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L278-L279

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
variable {L : LB X} {l m n : ℕ}

theorem GlobalTheory.powFn_powSecMk (n : ℕ) (f : ∀ i, Γ(X, L.U i)) (h) (J : PUnit → L.ι) :
    powFn (powSecMk n f h) J = resG X (powChart_eq J).le (f (J PUnit.unit)) := by sorry

attribute [defeq] GlobalTheory.powFn_powSecMk
