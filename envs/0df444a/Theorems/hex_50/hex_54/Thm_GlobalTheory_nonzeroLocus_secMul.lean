-- Prove2me | Theorems.hex_50.hex_54.Thm_GlobalTheory_nonzeroLocus_secMul
-- name    : GlobalTheory.nonzeroLocus_secMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:16:36.550588+00:00
-- url     : https://prove2.me/theorems/5054e74b-8a1b-431c-980f-cf02892bbc95
-- title:
--   Global Theory: nonzero Locus sec Mul
-- statement:
--   The Global Theory construction uses the nonzero Locus sec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L212-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L212-L225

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

theorem GlobalTheory.nonzeroLocus_secMul (s : (lbPow L m).Sec) (t : (lbPow L n).Sec) :
    nonzeroLocus (secMul s t) = nonzeroLocus s ⊓ nonzeroLocus t := by sorry
