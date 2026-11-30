-- Prove2me | Theorems.hex_65.hex_18.Thm_Formalism_ZeroFreeDirichlet_norm_disc_center_le
-- name    : Formalism.ZeroFreeDirichlet.norm_disc_center_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:42:44.581312+00:00
-- url     : https://prove2.me/theorems/6518f250-2dd4-480f-9858-d294cb3819e9
-- title:
--   Zero Free Dirichlet: norm disc center le
-- statement:
--   The Zero Free Dirichlet construction uses the norm disc center le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LogTwoLeLogAnalyticConductor.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LogTwoLeLogAnalyticConductor.lean#L44-L51

import Definitions.hex_b0.hex_62.Def_Formalism_LandauZeroFreeBounds_LogDerivRegionChiOf
import Definitions.hex_f1.hex_e1.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LogTwoLeLogAnalyticConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.norm_disc_center_le (t : ℝ) : ‖(21 / 20 : ℂ) + t * I‖ ≤ 21 / 20 + |t| := by sorry
