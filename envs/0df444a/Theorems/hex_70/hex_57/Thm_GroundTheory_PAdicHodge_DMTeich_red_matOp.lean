-- Prove2me | Theorems.hex_70.hex_57.Thm_GroundTheory_PAdicHodge_DMTeich_red_matOp
-- name    : GroundTheory.PAdicHodge.DMTeich.red_matOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:15:28.695819+00:00
-- url     : https://prove2.me/theorems/7057106a-b873-4401-af7e-2d8319df18e4
-- title:
--   DMTeich: red mat Op
-- statement:
--   The DMTeich construction uses the red mat Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L538-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L538-L543

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {ι : Type*}
variable [Fintype ι]
variable {e : ℕ}

theorem GroundTheory.PAdicHodge.DMTeich.red_matOp (A : Matrix ι ι Γ) {τ : Γ →+* Γ}
    (hτ : ∀ y, T.red (τ y) = T.red y ^ p ^ e) (x : ι → Γ) :
    redV T (matOp A τ x) = resOp T A e (redV T x) := by sorry
