-- Prove2me | Theorems.hex_a3.hex_66.Thm_GroundTheory_PAdicHodge_TeichLift_zpow_pow_comm
-- name    : GroundTheory.PAdicHodge.TeichLift.zpow_pow_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:44.299696+00:00
-- url     : https://prove2.me/theorems/a366596a-52ab-5d38-a023-75b099871cbb
-- title:
--   Teich Lift: zpow pow comm
-- statement:
--   The Teich Lift construction uses the zpow pow comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L60-L61

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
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

theorem GroundTheory.PAdicHodge.TeichLift.zpow_pow_comm (x : ℝ) (n : ℤ) (q : ℕ) : (x ^ n) ^ q = (x ^ q) ^ n := by sorry
