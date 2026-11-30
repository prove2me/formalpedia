-- Prove2me | Theorems.hex_58.hex_68.Thm_LateralTheory_DivDb_TangentIndexDvd_TanIndex_of
-- name    : LateralTheory.DivDb.TangentIndexDvd.TanIndex_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:24.786782+00:00
-- url     : https://prove2.me/theorems/58685197-f13b-5ab2-b028-a869a4bf3ea0
-- title:
--   Tangent Index Dvd: Tan Index of
-- statement:
--   The Tangent Index Dvd construction uses the Tan Index of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L83-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L83-L109

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_31.hex_37.Def_Development_EtaleCohomology_DivisorCycles_TangentIndexDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.TangentIndexDvd

theorem LateralTheory.DivDb.TangentIndexDvd.TanIndex_of (hChain : Chain) (hMul : ZclMul) : TanIndex := by sorry
