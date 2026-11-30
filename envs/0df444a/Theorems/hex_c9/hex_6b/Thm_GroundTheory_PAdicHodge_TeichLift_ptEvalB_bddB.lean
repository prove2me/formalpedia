-- Prove2me | Theorems.hex_c9.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_ptEvalB_bddB
-- name    : GroundTheory.PAdicHodge.TeichLift.ptEvalB_bddB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:35:00.584077+00:00
-- url     : https://prove2.me/theorems/c96b56a6-9629-473d-91d8-05189d68977f
-- title:
--   Teich Lift: pt Eval B bdd B
-- statement:
--   The Teich Lift construction uses the pt Eval B bdd B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L72-L74

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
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
  {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.ptEvalB_bddB (U : Γ) (N : ℕ) :
    T.ptEvalB hξ (T.bddB U N) = T.ptPi hξ ^ (-(N : ℤ)) * T.ptE hξ U := by sorry
