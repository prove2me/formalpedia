-- Prove2me | Theorems.hex_d0.hex_48.Thm_LateralTheory_E_EtLiftPf_EtLift_of
-- name    : LateralTheory.E.EtLiftPf.EtLift_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:24.123141+00:00
-- url     : https://prove2.me/theorems/d04832a3-c742-5752-a033-a8ced370f234
-- title:
--   Et Lift Pf: Et Lift of
-- statement:
--   The Et Lift Pf construction uses the Et Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLiftPf.lean#L10-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtLiftPf.lean#L10-L129

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_6b.hex_08.Def_Development_EtaleCohomology_EtaleSheaves_EtLiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.EtLiftPf
set_option linter.style.haveILetI false

theorem LateralTheory.E.EtLiftPf.EtLift_of : LateralTheory.E.t_E1Cut.EtLift := by sorry
