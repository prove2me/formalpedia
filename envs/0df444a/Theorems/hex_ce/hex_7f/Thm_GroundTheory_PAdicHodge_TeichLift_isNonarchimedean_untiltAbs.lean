-- Prove2me | Theorems.hex_ce.hex_7f.Thm_GroundTheory_PAdicHodge_TeichLift_isNonarchimedean_untiltAbs
-- name    : GroundTheory.PAdicHodge.TeichLift.isNonarchimedean_untiltAbs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:13:04.578094+00:00
-- url     : https://prove2.me/theorems/ce7f4c02-f65f-4046-88e1-1c376bffc9fe
-- title:
--   Teich Lift: is Nonarchimedean untilt Abs
-- statement:
--   The Teich Lift construction uses the is Nonarchimedean untilt Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUntilt.lean#L835-L852
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUntilt.lean#L835-L852

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int}
variable (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.isNonarchimedean_untiltAbs (x y : T.UntiltFrac hξ) :
    T.untiltAbs hξ (x + y) ≤ max (T.untiltAbs hξ x) (T.untiltAbs hξ y) := by sorry
