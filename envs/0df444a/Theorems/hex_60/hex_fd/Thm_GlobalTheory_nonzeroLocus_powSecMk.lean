-- Prove2me | Theorems.hex_60.hex_fd.Thm_GlobalTheory_nonzeroLocus_powSecMk
-- name    : GlobalTheory.nonzeroLocus_powSecMk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:16:32.312807+00:00
-- url     : https://prove2.me/theorems/60fd769c-f7ce-4b8c-b73f-fea7c0f7b1f5
-- title:
--   Global Theory: nonzero Locus pow Sec Mk
-- statement:
--   The Global Theory construction uses the nonzero Locus pow Sec Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L281-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L281-L295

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

theorem GlobalTheory.nonzeroLocus_powSecMk (n : ℕ) (f : ∀ i, Γ(X, L.U i)) (h) :
    nonzeroLocus (powSecMk n f h) = ⨆ i, X.basicOpen (f i) := by sorry
