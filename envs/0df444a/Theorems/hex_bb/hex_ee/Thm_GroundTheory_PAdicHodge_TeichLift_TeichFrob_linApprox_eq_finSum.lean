-- Prove2me | Theorems.hex_bb.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linApprox_eq_finSum
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.linApprox_eq_finSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:22.283312+00:00
-- url     : https://prove2.me/theorems/bbeeba30-2712-467c-bc9d-b6099aaff6c2
-- title:
--   Teich Frob: lin Approx eq fin Sum
-- statement:
--   The Teich Frob construction uses the lin Approx eq fin Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L47-L51

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.linApprox_eq_finSum (α γ y : Γ) (r : ℕ → L → L) (n : ℕ) :
    F.linApprox α γ y r n = T.finSum (F.linCoeff α γ y r) n := by sorry
