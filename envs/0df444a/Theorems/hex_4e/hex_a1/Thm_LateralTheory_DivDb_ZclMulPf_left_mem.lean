-- Prove2me | Theorems.hex_4e.hex_a1.Thm_LateralTheory_DivDb_ZclMulPf_left_mem
-- name    : LateralTheory.DivDb.ZclMulPf.left_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:17.995129+00:00
-- url     : https://prove2.me/theorems/4ea1dd4f-02a9-509c-a403-c3209501b14a
-- title:
--   Zcl Mul Pf: left mem
-- statement:
--   The Zcl Mul Pf construction uses the left mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ZclMulPf.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ZclMulPf.lean#L8-L19

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_43.hex_ec.Def_Development_EtaleCohomology_DivisorCycles_ZclMulPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ZclMulPf
open LateralTheory.DivDb

theorem LateralTheory.DivDb.ZclMulPf.left_mem (hC : Chain) {C : Type} [Field C] {N : ℕ} (S : Submonoid (Mat C N))
    (s : Mat C N) (hs : s ∈ S) (y : Mat C N) (hy : y ∈ Zcl (S : Set (Mat C N))) :
    s * y ∈ Zcl (S : Set (Mat C N)) := by sorry
