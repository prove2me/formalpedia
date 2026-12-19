-- Prove2me | Theorems.hex_9d.hex_01.Thm_GroundTheory_PAdicHodge_TeichLift_normPt_eq_mul_of_assoc
-- name    : GroundTheory.PAdicHodge.TeichLift.normPt_eq_mul_of_assoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:09:48.632386+00:00
-- url     : https://prove2.me/theorems/9d010976-e9a3-5a9c-952c-9974c742610f
-- title:
--   Teich Lift: norm Pt eq mul of assoc
-- statement:
--   The Teich Lift construction uses the norm Pt eq mul of assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L54-L70

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.normPt_eq_mul_of_assoc {ξ η : T.int} (hξ : T.IsPrimOne ξ) (hη : T.IsPrimOne η) {u : T.int}
    (hu : IsUnit u) (h : (η : Γ) = u * ξ) :
    T.normPt hξ = T.normPt hη *
      algebraMap Γ T.B ((T.ξtail η : Γ) * ((hu.unit⁻¹ : T.intˣ) : T.int) * (T.vInv hξ : Γ)) := by sorry
