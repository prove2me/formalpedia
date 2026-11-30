-- Prove2me | Theorems.hex_7e.hex_a1.Thm_LateralTheory_E_TwGenNZACPf_prim_isPrimitiveRoot
-- name    : LateralTheory.E.TwGenNZACPf.prim_isPrimitiveRoot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:16.963567+00:00
-- url     : https://prove2.me/theorems/7ea14b3b-41b3-41d3-be4d-eee69631fee4
-- title:
--   Tw Gen NZACPf: prim is Primitive Root
-- statement:
--   The Tw Gen NZACPf construction uses the prim is Primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L11-L15

import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
import Definitions.hex_f5.hex_a3.Def_Development_EtaleCohomology_EtaleSheaves_TwGenNZACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.TwGenNZACPf
variable {q : ℕ} [NeZero q] {L : Type} [Field L]

theorem LateralTheory.E.TwGenNZACPf.prim_isPrimitiveRoot (z : Prim q L) : IsPrimitiveRoot z.1 q := by sorry
