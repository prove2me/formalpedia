-- Prove2me | Theorems.hex_98.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ne_zero_of_annNorm_sub_lt
-- name    : GroundTheory.PAdicHodge.TeichLift.coe_ne_zero_of_annNorm_sub_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:15.556294+00:00
-- url     : https://prove2.me/theorems/98592b48-fcdc-5b28-97ad-7df4c8d93463
-- title:
--   Teich Lift: coe ne zero of ann Norm sub lt
-- statement:
--   The Teich Lift construction uses the coe ne zero of ann Norm sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L271-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L271-L276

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

theorem GroundTheory.PAdicHodge.TeichLift.coe_ne_zero_of_annNorm_sub_lt {v : T.Ann ρ0 σ0} {c : T.Econ ρ0} (r : AnnRad ρ0 σ0)
    (hc : T.annNorm ρ0 σ0 r (v - T.coeAnn c) < T.annNorm ρ0 σ0 r v) : (c : T.RobbaExt ρ0) ≠ 0 := by sorry
