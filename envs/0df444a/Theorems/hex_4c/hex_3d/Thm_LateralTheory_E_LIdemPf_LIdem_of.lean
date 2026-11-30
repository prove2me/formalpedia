-- Prove2me | Theorems.hex_4c.hex_3d.Thm_LateralTheory_E_LIdemPf_LIdem_of
-- name    : LateralTheory.E.LIdemPf.LIdem_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:12.287293+00:00
-- url     : https://prove2.me/theorems/4c3dae88-c53d-5ab5-bf35-463160b58de1
-- title:
--   LIdem Pf: LIdem of
-- statement:
--   The LIdem Pf construction uses the LIdem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemPf.lean#L8-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemPf.lean#L8-L67

import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Definitions.hex_67.hex_67.Def_Development_EtaleCohomology_EtaleSheaves_LIdemPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LIdemPf

theorem LateralTheory.E.LIdemPf.LIdem_of : LateralTheory.E.HensIdemCut.LIdem := by sorry
