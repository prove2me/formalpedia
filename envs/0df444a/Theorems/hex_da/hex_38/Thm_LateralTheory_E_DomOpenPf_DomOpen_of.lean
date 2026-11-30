-- Prove2me | Theorems.hex_da.hex_38.Thm_LateralTheory_E_DomOpenPf_DomOpen_of
-- name    : LateralTheory.E.DomOpenPf.DomOpen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:36.26232+00:00
-- url     : https://prove2.me/theorems/da383ed6-5e10-5215-9080-69dbab02f00d
-- title:
--   Dom Open Pf: Dom Open of
-- statement:
--   The Dom Open Pf construction uses the Dom Open of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L107-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L107-L116

import Definitions.hex_b2.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_EtAICPf
import Definitions.hex_02.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_DomOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.DomOpenPf

theorem LateralTheory.E.DomOpenPf.DomOpen_of : LateralTheory.E.EtAICPf.DomOpen := by sorry
