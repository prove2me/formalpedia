-- Prove2me | Theorems.hex_50.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_exists_next
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_next
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:47:40.528166+00:00
-- url     : https://prove2.me/theorems/50553c28-6ca3-472e-b12b-829b4aad4a83
-- title:
--   Teich Lift: exists next
-- statement:
--   The Teich Lift construction uses the exists next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L253-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L253-L298

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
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
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} {r : ℝ}
variable (h : 0 < r ∧ r < ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.exists_next (hx : x ≠ 0) (hm : 1 ≤ T.mult x r) (P : T.GoodPt x r h) :
    ∃ (s : L) (P' : T.GoodPt x r h), (P'.η : Γ) = P.η - T.teich s ∧ ‖s‖ < r ∧
      (∃ J : ℕ, 1 ≤ J ∧ (J : ℤ) ≤ T.mult x r ∧
        (‖s‖ / r) ^ J ≤ ‖T.ptEval P.hη (P.hrad.trans_le h.2.le) x‖ /
          T.extNorm ρ0 ⟨r, h.1, h.2.le⟩ x) ∧
      ‖T.ptEval P'.hη (P'.hrad.trans_le h.2.le) x‖ ≤
        ‖T.ptEval P.hη (P.hrad.trans_le h.2.le) x‖ * max r (‖s‖ / r) := by sorry
