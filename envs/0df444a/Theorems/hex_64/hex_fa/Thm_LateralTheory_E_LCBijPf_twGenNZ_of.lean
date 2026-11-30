-- Prove2me | Theorems.hex_64.hex_fa.Thm_LateralTheory_E_LCBijPf_twGenNZ_of
-- name    : LateralTheory.E.LCBijPf.twGenNZ_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:53.515906+00:00
-- url     : https://prove2.me/theorems/64fae732-6980-55a8-8897-7964f2a9033e
-- title:
--   LCBij Pf: tw Gen NZ of
-- statement:
--   The LCBij Pf construction uses the tw Gen NZ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCBijPf.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCBijPf.lean#L35-L46

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LCBijPf

theorem LateralTheory.E.LCBijPf.twGenNZ_of (hAC : TwGenNZAC) : TwGenNZ := by sorry
