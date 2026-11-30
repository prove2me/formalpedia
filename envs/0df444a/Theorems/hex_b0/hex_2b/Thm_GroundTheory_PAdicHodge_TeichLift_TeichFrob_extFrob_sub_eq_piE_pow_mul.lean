-- Prove2me | Theorems.hex_b0.hex_2b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_sub_eq_piE_pow_mul
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_sub_eq_piE_pow_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:23.234246+00:00
-- url     : https://prove2.me/theorems/b02b57a6-d71b-59ab-b28c-f6920ae13268
-- title:
--   Teich Frob: ext Frob sub eq pi E pow mul
-- statement:
--   The Teich Frob construction uses the ext Frob sub eq pi E pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L131-L138

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_sub_eq_piE_pow_mul {ρ : Set.Ioo (0 : ℝ) 1} (N : ℕ) (w : T.RobbaExt ρ) :
    F.extFrob ρ w - T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) w =
      T.piE (F.powRadius ρ) ^ N *
        (T.piInvE (F.powRadius ρ) ^ N * F.extFrob ρ w - T.res (F.powRadius_le_self ρ) w) := by sorry
