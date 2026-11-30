-- Prove2me | Theorems.hex_5e.hex_a9.Thm_LateralTheory_E_LCGoodPf_isClosed_ne
-- name    : LateralTheory.E.LCGoodPf.isClosed_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:24.250967+00:00
-- url     : https://prove2.me/theorems/5ea92940-33c9-56e9-ae1a-9c1bf58c568b
-- title:
--   LCGood Pf: is Closed ne
-- statement:
--   The LCGood Pf construction uses the is Closed ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCGoodPf.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCGoodPf.lean#L35-L41

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_27.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_LCGoodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory.E.t_E1Cut
open LateralTheory LateralTheory.E LateralTheory.E.LCGoodPf

theorem LateralTheory.E.LCGoodPf.isClosed_ne {X Y : Type} [TopologicalSpace X] (a b : LocallyConstant X Y) :
    IsClosed {x | a x ≠ b x} := by sorry
