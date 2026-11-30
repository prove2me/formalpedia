-- Prove2me | Theorems.hex_b6.hex_1f.Thm_LateralTheory_E_FibStalkPf_eqv_left
-- name    : LateralTheory.E.FibStalkPf.eqv_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:53.104129+00:00
-- url     : https://prove2.me/theorems/b61f7f03-278d-5bd0-a806-54bd5b2efb0a
-- title:
--   Fib Stalk Pf: eqv left
-- statement:
--   The Fib Stalk Pf construction uses the eqv left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibStalkPf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibStalkPf.lean#L20-L26

import Definitions.hex_55.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibClosedPf
import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf
open LateralTheory LateralTheory.E LateralTheory.E.FibStalkPf

theorem LateralTheory.E.FibStalkPf.eqv_left {q : ℕ} {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} {F : Shv (ZMod q)} (h : Eqv _ (f ≫ g) F) (hg : Eqv _ g F) :
    Eqv _ f F := by sorry
