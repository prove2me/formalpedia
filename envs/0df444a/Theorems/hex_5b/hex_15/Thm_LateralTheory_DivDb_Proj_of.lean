-- Prove2me | Theorems.hex_5b.hex_15.Thm_LateralTheory_DivDb_Proj_of
-- name    : LateralTheory.DivDb.Proj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:26.130791+00:00
-- url     : https://prove2.me/theorems/5b1546fc-1f55-5a50-9cf2-58187dec0de8
-- title:
--   Div Db: Proj of
-- statement:
--   The Div Db construction uses the Proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L56-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L56-L100

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_53.hex_51.Def_Development_EtaleCohomology_DivisorCycles_ProjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.ProjPf

theorem LateralTheory.DivDb.Proj_of : Proj := by sorry
