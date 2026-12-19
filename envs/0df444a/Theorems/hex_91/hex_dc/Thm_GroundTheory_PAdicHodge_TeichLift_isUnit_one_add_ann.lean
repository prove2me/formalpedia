-- Prove2me | Theorems.hex_91.hex_dc.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_one_add_ann
-- name    : GroundTheory.PAdicHodge.TeichLift.isUnit_one_add_ann
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:16.692958+00:00
-- url     : https://prove2.me/theorems/91dc4425-c57b-5d0a-a9a1-a2b50d9f6482
-- title:
--   Teich Lift: is Unit one add ann
-- statement:
--   The Teich Lift construction uses the is Unit one add ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L40-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L40-L118

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.isUnit_one_add_ann (e : T.Ann ρ0 σ0) (h1 : T.annNorm ρ0 σ0 (annIn ρ0 σ0) e < 1)
    (h2 : T.annNorm ρ0 σ0 (annOut ρ0 σ0) e < 1) : IsUnit (1 + e) := by sorry
