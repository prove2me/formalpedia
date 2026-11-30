-- Prove2me | Theorems.hex_4c.hex_b3.Thm_LateralTheory_E_LCBijPf_LCBij_of
-- name    : LateralTheory.E.LCBijPf.LCBij_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:57.023732+00:00
-- url     : https://prove2.me/theorems/4cb3b95b-cc41-4a48-b8c8-369bf1cd5ab1
-- title:
--   LCBij Pf: LCBij of
-- statement:
--   The LCBij Pf construction uses the LCBij of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCBijPf.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCBijPf.lean#L80-L81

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

theorem LateralTheory.E.LCBijPf.LCBij_of (hT : TwGenNZAC) (hS : LCSurj) : LateralTheory.E.LocallyConstantH0.LCBij := by sorry
