-- Prove2me | Theorems.hex_ad.hex_0d.Thm_LateralTheory_EWeil_AbsContPf_norm_smul_le
-- name    : LateralTheory.EWeil.AbsContPf.norm_smul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:33:52.603729+00:00
-- url     : https://prove2.me/theorems/ad0dd201-2113-5924-8173-1f82a8aa39bb
-- title:
--   Abs Cont Pf: norm smul le
-- statement:
--   The Abs Cont Pf construction uses the norm smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsContPf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsContPf.lean#L16-L17

import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
import Definitions.hex_e7.hex_4a.Def_Development_EtaleCohomology_WeilConjectures_AbsContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsContPf
universe u v
open LateralTheory.EWeil.ContinCut

theorem LateralTheory.EWeil.AbsContPf.norm_smul_le (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) (q : ℚ_[l]) : ‖a • q‖ = ‖a‖ * ‖q‖ := by sorry
