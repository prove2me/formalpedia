-- Prove2me | Theorems.hex_4e.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_sub_ofAll
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_sub_ofAll
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:38.615384+00:00
-- url     : https://prove2.me/theorems/4ec7ea00-39fa-5238-9eea-aa0466d918ad
-- title:
--   Teich Frob: ext Frob sub of All
-- statement:
--   The Teich Frob construction uses the ext Frob sub of All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L299-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L299-L304

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_sub_ofAll (c : ℕ) (ρ0 : Set.Ioo (0 : ℝ) 1) {b : T.B} (hb : T.ConvAll b) :
    F.extFrob ρ0 (T.ofAll b hb ρ0) -
      T.πExt (F.powRadius ρ0) ^ c * T.res (F.powRadius_le_self ρ0) (T.ofAll b hb ρ0) =
      T.ofAll (F.toB b - algebraMap Γ T.B T.π ^ c * b)
        ((F.convAll_toB hb).sub ((convAll_π_pow c).mul hb)) (F.powRadius ρ0) := by sorry
