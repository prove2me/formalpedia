-- Prove2me | Theorems.hex_91.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistDiff_one_apply
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistDiff_one_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:01.750225+00:00
-- url     : https://prove2.me/theorems/9185bb09-2517-591a-ac04-24bfdb2d508a
-- title:
--   Teich Frob: twist Diff one apply
-- statement:
--   The Teich Frob construction uses the twist Diff one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean#L126-L129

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.twistDiff_one_apply {ρ : Set.Ioo (0 : ℝ) 1} (N : ℕ) (w : Fin 1 → T.RobbaExt ρ) :
    twistDiff (F := F) (1 : Matrix (Fin 1) (Fin 1) (T.RobbaExt ρ)) N w 0 =
      T.piInvE (F.powRadius ρ) ^ N * F.extFrob ρ (w 0) - T.res (F.powRadius_le_self ρ) (w 0) := by sorry
