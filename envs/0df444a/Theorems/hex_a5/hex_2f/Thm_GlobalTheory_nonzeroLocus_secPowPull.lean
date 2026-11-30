-- Prove2me | Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
-- name    : GlobalTheory.nonzeroLocus_secPowPull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:16:22.5621+00:00
-- url     : https://prove2.me/theorems/a52ffbb2-ea9a-48e5-a65c-b6a17ce1e8bc
-- title:
--   Global Theory: nonzero Locus sec Pow Pull
-- statement:
--   The Global Theory construction uses the nonzero Locus sec Pow Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L374-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L374-L375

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

theorem GlobalTheory.nonzeroLocus_secPowPull (s : (lbPow L n).Sec) (f : Y ⟶ X) :
    nonzeroLocus (secPowPull s f) = f ⁻¹ᵁ nonzeroLocus s := by sorry
