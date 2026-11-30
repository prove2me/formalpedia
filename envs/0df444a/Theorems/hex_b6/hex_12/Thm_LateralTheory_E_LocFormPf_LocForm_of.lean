-- Prove2me | Theorems.hex_b6.hex_12.Thm_LateralTheory_E_LocFormPf_LocForm_of
-- name    : LateralTheory.E.LocFormPf.LocForm_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:09.209506+00:00
-- url     : https://prove2.me/theorems/b6126a4f-481f-519a-8e13-547475dd1f91
-- title:
--   Loc Form Pf: Loc Form of
-- statement:
--   The Loc Form Pf construction uses the Loc Form of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L135-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L135-L153

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf

theorem LateralTheory.E.LocFormPf.LocForm_of : LateralTheory.E.LCSurjPf.LocForm := by sorry
