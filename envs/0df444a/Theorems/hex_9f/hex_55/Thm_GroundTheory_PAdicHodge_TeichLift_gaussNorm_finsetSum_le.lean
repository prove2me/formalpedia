-- Prove2me | Theorems.hex_9f.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_finsetSum_le
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_finsetSum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:21:50.830217+00:00
-- url     : https://prove2.me/theorems/9f551f69-d355-4bb0-9f7d-58623a081ca8
-- title:
--   Teich Lift: gauss Norm finset Sum le
-- statement:
--   The Teich Lift construction uses the gauss Norm finset Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L211-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L211-L225

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → T.B) {ρ M : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ConvergesAt (T.coeffB (f i)) ρ ∧ gaussNorm (T.coeffB (f i)) ρ ≤ M) :
    ConvergesAt (T.coeffB (∑ i ∈ s, f i)) ρ ∧ gaussNorm (T.coeffB (∑ i ∈ s, f i)) ρ ≤ M := by sorry
