-- Prove2me | Theorems.hex_51.hex_d1.Thm_GroundTheory_PAdicHodge_TeichLift_idx_eq_of_near
-- name    : GroundTheory.PAdicHodge.TeichLift.idx_eq_of_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:22:33.853717+00:00
-- url     : https://prove2.me/theorems/51d1c5dc-fc2a-4c99-9c5b-d0354c06a783
-- title:
--   Teich Lift: idx eq of near
-- statement:
--   The Teich Lift construction uses the idx eq of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L102-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L102-L125

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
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
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.idx_eq_of_near {y y' : T.RobbaExt ρ0} (hy : y ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) {η : ℝ}
    (hη : 0 < η) (hηle : ρ + η ≤ ρ0)
    (hlt : ∀ σ : Set.Ioc (0 : ℝ) ρ0, ρ ≤ σ → (σ : ℝ) ≤ ρ + η →
      T.extNorm ρ0 σ (y - y') < T.extNorm ρ0 σ y) :
    T.lowIdx y ρ = T.lowIdx y' ρ ∧ T.highIdx y ρ = T.highIdx y' ρ := by sorry
