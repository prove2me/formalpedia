-- Prove2me | Theorems.hex_86.hex_b6.Thm_GroundTheory_PAdicHodge_TeichLift_idx_eq_of_domSet_singleton
-- name    : GroundTheory.PAdicHodge.TeichLift.idx_eq_of_domSet_singleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:50.891171+00:00
-- url     : https://prove2.me/theorems/86b66c95-0c0f-5dd2-9a8c-1ebf9120629f
-- title:
--   Teich Lift: idx eq of dom Set singleton
-- statement:
--   The Teich Lift construction uses the idx eq of dom Set singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L66-L69

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.idx_eq_of_domSet_singleton {a : ℤ → L} {ρ : ℝ} (hρ : 0 < ρ) (hc : ConvergesAt a ρ)
    (ha : a ≠ 0) {k : ℤ} (hk : k ∈ domSet a ρ) (huniq : ∀ n ∈ domSet a ρ, n = k) :
    lowIndex a ρ = k ∧ highIndex a ρ = k := by sorry
