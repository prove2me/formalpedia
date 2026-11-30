-- Prove2me | Theorems.hex_b7.hex_fc.Thm_GlobalTheory_exists_nonzeroLocus_eq_basicOpen
-- name    : GlobalTheory.exists_nonzeroLocus_eq_basicOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:26:26.679745+00:00
-- url     : https://prove2.me/theorems/b7fcd1a3-def7-48f9-b413-0dd80ea66388
-- title:
--   Global Theory: exists nonzero Locus eq basic Open
-- statement:
--   The Global Theory construction uses the exists nonzero Locus eq basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L194-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L194-L212

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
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
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}

theorem GlobalTheory.exists_nonzeroLocus_eq_basicOpen [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (s : (lbPow L n).Sec)
    (f : Γ(X, nonzeroLocus s)) :
    ∃ k, 1 ≤ k ∧ ∃ u : (lbPow L (n * k)).Sec, nonzeroLocus u = X.basicOpen f := by sorry
