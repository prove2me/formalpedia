-- Prove2me | Theorems.hex_b1.hex_c1.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_iterate___eq_mul_of_mem_Gcon_a4b78a56a8ec
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_iterate___eq_mul_of_mem_Gcon_a4b78a56a8ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:28:09.545964+00:00
-- url     : https://prove2.me/theorems/b1c18770-96e1-5c97-ac98-fad4f8bb0a84
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists iterate   eq mul of mem Gcon a4b78a56a8ec: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists iterate   eq mul of mem Gcon a4b78a56
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists iterate   eq mul of mem Gcon a4b78a56a8ec construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob exists iterate   eq mul of mem Gcon a4b78a56a8ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean#L74-L78

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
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
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F G : T.TeichFrob)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_iterate___eq_mul_of_mem_Gcon_a4b78a56a8ec [IsAlgClosed L] (ha : 0 < F.a) {d : ℕ} (hd : 0 < d)
    {w : Γ} (hw : w ∈ T.Gcon) (hw0 : T.red w ≠ 0) :
    ∃ y ∈ T.Gcon, T.red y ≠ 0 ∧ F.φ^[d] y = w * y := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«exists_iterate_φ_eq_mul_of_mem_Gcon» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_iterate___eq_mul_of_mem_Gcon_a4b78a56a8ec
