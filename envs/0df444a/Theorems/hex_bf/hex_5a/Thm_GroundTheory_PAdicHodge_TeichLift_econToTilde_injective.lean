-- Prove2me | Theorems.hex_bf.hex_5a.Thm_GroundTheory_PAdicHodge_TeichLift_econToTilde_injective
-- name    : GroundTheory.PAdicHodge.TeichLift.econToTilde_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:23:13.994656+00:00
-- url     : https://prove2.me/theorems/bf5abdda-4096-5c05-bac9-ec7cdc1048e9
-- title:
--   Teich Lift: econ To Tilde injective
-- statement:
--   The Teich Lift construction uses the econ To Tilde injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnion.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnion.lean#L93-L94

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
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

theorem GroundTheory.PAdicHodge.TeichLift.econToTilde_injective (ρ0 : Set.Ioo (0 : ℝ) 1) : Function.Injective (T.econToTilde ρ0) := by sorry
