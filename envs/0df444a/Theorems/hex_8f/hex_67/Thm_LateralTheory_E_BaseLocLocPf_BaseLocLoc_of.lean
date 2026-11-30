-- Prove2me | Theorems.hex_8f.hex_67.Thm_LateralTheory_E_BaseLocLocPf_BaseLocLoc_of
-- name    : LateralTheory.E.BaseLocLocPf.BaseLocLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:15.344294+00:00
-- url     : https://prove2.me/theorems/8f67e458-ff5c-5fcb-833c-4b184bec307e
-- title:
--   Base Loc Loc Pf: Base Loc Loc of
-- statement:
--   The Base Loc Loc Pf construction uses the Base Loc Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseLocLocPf.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseLocLocPf.lean#L80-L82

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_4b.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_BaseLocLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.BaseLocLocPf

theorem LateralTheory.E.BaseLocLocPf.BaseLocLoc_of : LateralTheory.E.BaseAICPf.BaseLocLoc := by sorry
