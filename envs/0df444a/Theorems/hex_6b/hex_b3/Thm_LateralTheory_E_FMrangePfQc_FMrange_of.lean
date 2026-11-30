-- Prove2me | Theorems.hex_6b.hex_b3.Thm_LateralTheory_E_FMrangePfQc_FMrange_of
-- name    : LateralTheory.E.FMrangePfQc.FMrange_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:32.910727+00:00
-- url     : https://prove2.me/theorems/6bb36f48-98b6-579f-85ee-52154f4c44f8
-- title:
--   FMrange Pf Qc: FMrange of
-- statement:
--   The FMrange Pf Qc construction uses the FMrange of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePfQc.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePfQc.lean#L49-L50

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_30.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePfQc
import Theorems.hex_b8.hex_f7.Thm_LateralTheory_E_FMrangePf_FMrange_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePfQc

theorem LateralTheory.E.FMrangePfQc.FMrange_of (hI : IdemLift) : FMrange := by sorry
