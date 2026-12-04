-- Prove2me | Theorems.hex_6c.hex_c2.Thm_GroundTheory_PAdicHodge_TeichLift_exists_zero_of_goodPt
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_zero_of_goodPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:45:59.708149+00:00
-- url     : https://prove2.me/theorems/6cc24445-4f8a-592c-b5bd-40a3ab8654b7
-- title:
--   Teich Lift: exists zero of good Pt
-- statement:
--   The Teich Lift construction uses the exists zero of good Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L338-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L338-L582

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
variable [IsAlgClosed L] [CompleteSpace L] {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} {r : ℝ}
  (h : 0 < r ∧ r < ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.exists_zero_of_goodPt (hx : x ≠ 0) (hm : 1 ≤ T.mult x r) (P0 : T.GoodPt x r h) :
    ∃ (η : T.int) (hη : T.IsPrimOne η) (hrad : T.ptRad η = r),
      T.ptEval hη (hrad.trans_le h.2.le) x = 0 := by sorry
