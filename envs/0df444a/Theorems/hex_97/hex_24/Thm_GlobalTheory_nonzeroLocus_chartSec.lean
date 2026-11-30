-- Prove2me | Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
-- name    : GlobalTheory.nonzeroLocus_chartSec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:15:46.466358+00:00
-- url     : https://prove2.me/theorems/9724d20b-bad9-407a-b4ad-1f344e0099af
-- title:
--   Global Theory: nonzero Locus chart Sec
-- statement:
--   The Global Theory construction uses the nonzero Locus chart Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L32-L46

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

theorem GlobalTheory.nonzeroLocus_chartSec (a : ChartPull A' A h) (s : A.Sec)
    (hc : ∀ (y : Y') j, h y ∈ A.U j → ∃ i, y ∈ A'.U i) :
    nonzeroLocus (chartSec a s) = h ⁻¹ᵁ nonzeroLocus s := by sorry
