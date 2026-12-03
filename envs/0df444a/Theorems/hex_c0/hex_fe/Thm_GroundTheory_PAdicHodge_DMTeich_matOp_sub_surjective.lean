-- Prove2me | Theorems.hex_c0.hex_fe.Thm_GroundTheory_PAdicHodge_DMTeich_matOp_sub_surjective
-- name    : GroundTheory.PAdicHodge.DMTeich.matOp_sub_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:21:17.476991+00:00
-- url     : https://prove2.me/theorems/c0fe5263-97c0-4447-8f5d-94718060d384
-- title:
--   DMTeich: mat Op sub surjective
-- statement:
--   The DMTeich construction uses the mat Op sub surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L577-L588
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L577-L588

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
variable [IsAlgClosed L]
variable (U)

theorem GroundTheory.PAdicHodge.DMTeich.matOp_sub_surjective (he : 0 < e) (A : Matrix ι ι Γ) {τ : Γ →+* Γ}
    (hτ : ∀ y, T.red (τ y) = T.red y ^ p ^ e) (hτϖ : τ U.ϖ0 = U.ϖ0) (z : ι → Γ) :
    ∃ x, matOp A τ x - x = z := by sorry
