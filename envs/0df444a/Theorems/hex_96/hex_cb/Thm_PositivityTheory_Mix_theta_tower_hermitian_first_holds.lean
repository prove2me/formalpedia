-- Prove2me | Theorems.hex_96.hex_cb.Thm_PositivityTheory_Mix_theta_tower_hermitian_first_holds
-- name    : PositivityTheory.Mix.theta_tower_hermitian_first_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:37:02.140997+00:00
-- url     : https://prove2.me/theorems/96cb13d8-ae85-5045-a716-faa24cc3509e
-- title:
--   Mix: theta tower hermitian first holds
-- statement:
--   The Mix construction uses the theta tower hermitian first holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/ThetaTowerHermitianSecondHolds.lean#L4-L4
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/ThetaTowerHermitianSecondHolds.lean#L4-L4

import Definitions.hex_ed.hex_d8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LeavesX
import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Definitions.hex_a3.hex_d9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ThetaTowerHermitianSecondHolds
import Theorems.hex_22.hex_50.Thm_PositivityTheory_Mix_adelic_estimates_holds
import Theorems.hex_85.hex_c8.Thm_PositivityTheory_ThKF0_Chr_theta_tower_hermitian_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.Mix.theta_tower_hermitian_first_holds : type_of% (PositivityTheory.ThKF0.Chr.theta_tower_hermitian_first PositivityTheory.Mix.adelic_estimates_holds) := by sorry
