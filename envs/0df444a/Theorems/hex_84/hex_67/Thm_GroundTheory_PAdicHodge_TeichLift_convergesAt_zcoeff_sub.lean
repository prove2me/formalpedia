-- Prove2me | Theorems.hex_84.hex_67.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_zcoeff_sub
-- name    : GroundTheory.PAdicHodge.TeichLift.convergesAt_zcoeff_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:12:03.855837+00:00
-- url     : https://prove2.me/theorems/8467ce57-62f7-4460-9c1f-fe0c918449b3
-- title:
--   Teich Lift: converges At zcoeff sub
-- statement:
--   The Teich Lift construction uses the converges At zcoeff sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L166-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L166-L170

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [CompleteSpace L]
omit [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.convergesAt_zcoeff_sub {x y : Γ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : ConvergesAt (T.zcoeff x) ρ) (hy : ConvergesAt (T.zcoeff y) ρ) :
    ConvergesAt (T.zcoeff (x - y)) ρ := by sorry
