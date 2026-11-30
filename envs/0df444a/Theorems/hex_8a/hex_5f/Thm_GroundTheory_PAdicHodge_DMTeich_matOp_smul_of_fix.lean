-- Prove2me | Theorems.hex_8a.hex_5f.Thm_GroundTheory_PAdicHodge_DMTeich_matOp_smul_of_fix
-- name    : GroundTheory.PAdicHodge.DMTeich.matOp_smul_of_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:05.618387+00:00
-- url     : https://prove2.me/theorems/8a5f55ea-6f02-5b70-b615-4eb330dd86c0
-- title:
--   DMTeich: mat Op smul of fix
-- statement:
--   The DMTeich construction uses the mat Op smul of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L500-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L500-L505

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

theorem GroundTheory.PAdicHodge.DMTeich.matOp_smul_of_fix (A : Matrix ι ι Γ) {τ : Γ →+* Γ} {c : Γ} (hc : τ c = c) (x : ι → Γ) :
    matOp A τ (c • x) = c • matOp A τ x := by sorry
