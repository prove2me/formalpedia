-- Prove2me | Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
-- name    : GlobalTheory.IsAmpleLB.exists_affine_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:09:05.63888+00:00
-- url     : https://prove2.me/theorems/5c73f5ba-19a7-5761-93b8-7ff8dc4d7f52
-- title:
--   Is Ample LB: exists affine le
-- statement:
--   The Is Ample LB construction uses the exists affine le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L191-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L191-L198

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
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
variable {X Y : Scheme.{0}}
variable {L M : LB X}

theorem GlobalTheory.IsAmpleLB.exists_affine_le (h : IsAmpleLB L) {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, x ∈ nonzeroLocus s ∧ nonzeroLocus s ≤ U ∧ IsAffineOpen (nonzeroLocus s) := by sorry
