-- Prove2me | Theorems.hex_a0.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_idx_zcoeff_prim
-- name    : GroundTheory.PAdicHodge.TeichLift.idx_zcoeff_prim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:48:41.483136+00:00
-- url     : https://prove2.me/theorems/a055327d-7227-5051-badb-097ac41df393
-- title:
--   Teich Lift: idx zcoeff prim
-- statement:
--   The Teich Lift construction uses the idx zcoeff prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L72-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L72-L134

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
include hξ

theorem GroundTheory.PAdicHodge.TeichLift.idx_zcoeff_prim {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    lowIndex (T.zcoeff (ξ : Γ)) σ = (if σ ≤ T.ptRad ξ then 0 else 1) ∧
      highIndex (T.zcoeff (ξ : Γ)) σ = (if σ < T.ptRad ξ then 0 else 1) := by sorry
