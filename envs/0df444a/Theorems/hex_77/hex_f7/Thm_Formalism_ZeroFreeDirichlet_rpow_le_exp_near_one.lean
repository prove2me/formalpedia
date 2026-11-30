-- Prove2me | Theorems.hex_77.hex_f7.Thm_Formalism_ZeroFreeDirichlet_rpow_le_exp_near_one
-- name    : Formalism.ZeroFreeDirichlet.rpow_le_exp_near_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:52:52.24818+00:00
-- url     : https://prove2.me/theorems/77f7deff-1e0f-43a6-8c25-8b6f50e5eb38
-- title:
--   Zero Free Dirichlet: rpow le exp near one
-- statement:
--   The Zero Free Dirichlet construction uses the rpow le exp near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LDerivNearOne.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LDerivNearOne.lean#L45-L48

import Definitions.hex_b0.hex_62.Def_Formalism_LandauZeroFreeBounds_LogDerivRegionChiOf
import Definitions.hex_8d.hex_80.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LGrowth
import Definitions.hex_cb.hex_bd.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LDerivNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Finset
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.rpow_le_exp_near_one (q : ℕ) (hq : 3 ≤ q) (x : ℝ) (hx : 1 ≤ x) (hxq : x ≤ q) :
    x ^ (3 / (2 * Real.log (3 * q))) ≤ Real.exp (3 / 2) := by sorry
