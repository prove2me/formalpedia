-- Prove2me | Theorems.hex_5e.hex_06.Thm_LateralTheory_E_TwGenNZACPf_fv_rel
-- name    : LateralTheory.E.TwGenNZACPf.fv_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:29:40.518136+00:00
-- url     : https://prove2.me/theorems/5e066d29-3822-5650-8698-ad2cc8551368
-- title:
--   Tw Gen NZACPf: fv rel
-- statement:
--   The Tw Gen NZACPf construction uses the fv rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L34-L50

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

theorem LateralTheory.E.TwGenNZACPf.fv_rel (i : ℤ) (z : Prim q L) (ζ ξ : Prim q L) (a : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    fv q i z.1 ξ.1 = ((a ^ i : (ZMod q)ˣ) : ZMod q) * fv q i z.1 ζ.1 := by sorry
