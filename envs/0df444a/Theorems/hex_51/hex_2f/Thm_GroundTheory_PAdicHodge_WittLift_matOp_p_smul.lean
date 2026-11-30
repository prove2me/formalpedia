-- Prove2me | Theorems.hex_51.hex_2f.Thm_GroundTheory_PAdicHodge_WittLift_matOp_p_smul
-- name    : GroundTheory.PAdicHodge.WittLift.matOp_p_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:07.091691+00:00
-- url     : https://prove2.me/theorems/512f4b7f-0321-4026-8c89-a5df59f9a92b
-- title:
--   Witt Lift: mat Op p smul
-- statement:
--   The Witt Lift construction uses the mat Op p smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L118-L123

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
omit [CharP k p]

theorem GroundTheory.PAdicHodge.WittLift.matOp_p_smul (A : Matrix ι ι (𝕎 k)) (τ : 𝕎 k →+* 𝕎 k) (x : ι → 𝕎 k) :
    matOp A τ ((p : 𝕎 k) • x) = (p : 𝕎 k) • matOp A τ x := by sorry
