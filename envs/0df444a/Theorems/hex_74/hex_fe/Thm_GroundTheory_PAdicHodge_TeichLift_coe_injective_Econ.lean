-- Prove2me | Theorems.hex_74.hex_fe.Thm_GroundTheory_PAdicHodge_TeichLift_coe_injective_Econ
-- name    : GroundTheory.PAdicHodge.TeichLift.coe_injective_Econ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:24:56.763222+00:00
-- url     : https://prove2.me/theorems/74fefa1f-4ef6-4c98-8715-318e4cbd085d
-- title:
--   Teich Lift: coe injective Econ
-- statement:
--   The Teich Lift construction uses the coe injective Econ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaComplete.lean#L405-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaComplete.lean#L405-L406

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.coe_injective_Econ : Function.Injective ((↑) : T.Econ ρ0 → T.RobbaExt ρ0) := by sorry
