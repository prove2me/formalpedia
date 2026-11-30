-- Prove2me | Theorems.hex_da.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_gaussNorm_le
-- name    : GroundTheory.PAdicHodge.TeichLift.DigLe.gaussNorm_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:47.183184+00:00
-- url     : https://prove2.me/theorems/dab9630d-e8f7-5892-9e17-a3ae42772b1d
-- title:
--   Dig Le: gauss Norm le
-- statement:
--   The Dig Le construction uses the gauss Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L63-L66

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.DigLe.gaussNorm_le {x : Γ} {Θ : ℝ} (hx : T.DigLe x Θ) (hΘ : 0 ≤ Θ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : gaussNorm (T.zcoeff x) r ≤ Θ := by sorry
