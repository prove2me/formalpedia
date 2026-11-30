-- Prove2me | Theorems.hex_6b.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_sum_range_sub_le
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_sum_range_sub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:50:28.642897+00:00
-- url     : https://prove2.me/theorems/6ba61d21-12d9-44c3-b874-b953aeb5543f
-- title:
--   Teich Lift: gauss Norm sum range sub le
-- statement:
--   The Teich Lift construction uses the gauss Norm sum range sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L282-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L282-L293

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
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

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_sum_range_sub_le (f : ℕ → T.B) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf : ∀ n, ConvergesAt (T.coeffB (f n)) ρ) {δ : ℝ} (hδ : 0 ≤ δ) {N0 : ℕ}
    (h : ∀ n, N0 ≤ n → gaussNorm (T.coeffB (f n)) ρ ≤ δ) (m n : ℕ) (hm : N0 ≤ m) (hn : N0 ≤ n) :
    gaussNorm (T.coeffB (∑ k ∈ Finset.range m, f k - ∑ k ∈ Finset.range n, f k)) ρ ≤ δ := by sorry
