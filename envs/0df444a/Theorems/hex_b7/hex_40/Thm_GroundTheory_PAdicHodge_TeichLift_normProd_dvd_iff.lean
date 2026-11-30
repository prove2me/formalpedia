-- Prove2me | Theorems.hex_b7.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_dvd_iff
-- name    : GroundTheory.PAdicHodge.TeichLift.normProd_dvd_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:31:47.021184+00:00
-- url     : https://prove2.me/theorems/b740a8cf-98a8-5fe1-98f2-13717cdbce49
-- title:
--   Teich Lift: norm Prod dvd iff
-- statement:
--   The Teich Lift construction uses the norm Prod dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L331-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean#L331-L335

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.normProd_dvd_iff (l : List T.Pt) (x : T.RobbaExt ρ0) :
    T.normProd ρ0 l ∣ x ↔ T.ptProd ρ0 l ∣ x := by sorry
