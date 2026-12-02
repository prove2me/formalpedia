-- Prove2me | Theorems.hex_6d.hex_ad.Thm_LateralTheory_EWeil_AbsorbPf_Sys2_of
-- name    : LateralTheory.EWeil.AbsorbPf.Sys2_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:35:59.86816+00:00
-- url     : https://prove2.me/theorems/6dad4974-d0e9-593d-b883-79b59285137f
-- title:
--   Absorb Pf: Sys2 of
-- statement:
--   The Absorb Pf construction uses the Sys2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L64-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L64-L125

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf

theorem LateralTheory.EWeil.AbsorbPf.Sys2_of (hM : Model) (hP : Pair) (hC : Coeq) : LateralTheory.E.AbsorbPf.Sys2 := by sorry
