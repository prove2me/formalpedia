-- Prove2me | Theorems.hex_c7.hex_55.Thm_GroundTheory_PAdicHodge_WittLift_resOp_smul
-- name    : GroundTheory.PAdicHodge.WittLift.resOp_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:16:04.710901+00:00
-- url     : https://prove2.me/theorems/c755ac64-a6e7-4b6a-805f-472cb74e71f3
-- title:
--   Witt Lift: res Op smul
-- statement:
--   The Witt Lift construction uses the res Op smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L145-L150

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
variable {e : ℕ}

theorem GroundTheory.PAdicHodge.WittLift.resOp_smul (A : Matrix ι ι (𝕎 k)) (c : k) (x : ι → k) :
    resOp A e (c • x) = c ^ p ^ e • resOp A e x := by sorry
