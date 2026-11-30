-- Prove2me | Theorems.hex_d3.hex_07.Thm_LateralTheory_E_TwGenNZACPf_field_nz
-- name    : LateralTheory.E.TwGenNZACPf.field_nz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:03.867277+00:00
-- url     : https://prove2.me/theorems/d3070f0d-e100-569c-8ffb-af19fbb08e27
-- title:
--   Tw Gen NZACPf: field nz
-- statement:
--   The Tw Gen NZACPf construction uses the field nz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L74-L83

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

theorem LateralTheory.E.TwGenNZACPf.field_nz (i : ℤ) (z : Prim q L) (c : ZMod q)
    (h : c.val • (Submodule.Quotient.mk (Finsupp.single z 1) : (Prim q L →₀ ULift.{1} (ZMod q)) ⧸ twRel q i L) = 0) :
    c = 0 := by sorry
