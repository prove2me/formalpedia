-- Prove2me | Theorems.hex_6f.hex_3f.Thm_LateralTheory_E_HZeroPf_connected_of_AICSch
-- name    : LateralTheory.E.HZeroPf.connected_of_AICSch
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:18.361646+00:00
-- url     : https://prove2.me/theorems/6f3f0a7f-d308-5cf3-bf57-80861abeed02
-- title:
--   HZero Pf: connected of AICSch
-- statement:
--   The HZero Pf construction uses the connected of AICSch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HZeroPf.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HZeroPf.lean#L15-L17

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.HZeroPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.HZeroPf.connected_of_AICSch {X : Scheme.{0}} (h : AICSch X) : ConnectedSpace X := by sorry
