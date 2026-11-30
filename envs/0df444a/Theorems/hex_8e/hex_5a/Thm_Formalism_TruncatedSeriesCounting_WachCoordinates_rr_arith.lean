-- Prove2me | Theorems.hex_8e.hex_5a.Thm_Formalism_TruncatedSeriesCounting_WachCoordinates_rr_arith
-- name    : Formalism.TruncatedSeriesCounting.WachCoordinates.rr_arith
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:47:45.283124+00:00
-- url     : https://prove2.me/theorems/8e5aaee3-49a1-5a99-80eb-efd8726ab71f
-- title:
--   Wach Coordinates: rr arith
-- statement:
--   The Wach Coordinates construction uses the rr arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/RrBound.lean#L46-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/RrBound.lean#L46-L98

import Definitions.hex_3f.hex_27.Def_Formalism_TruncatedSeriesCounting_AprimeArith
import Definitions.hex_18.hex_30.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_RrBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.WachCoordinates
open Finset

theorem Formalism.TruncatedSeriesCounting.WachCoordinates.rr_arith (l d G h y C L s r q : ℝ) (hld : l = d + 1) (hd2 : 2 ≤ d) (hG0 : 0 ≤ G)
    (hh0 : 0 ≤ h) (hy0 : 0 ≤ y) (hC0 : 0 ≤ C) (hCL : C ≤ 3 + L) (hL0 : 0 ≤ L)
    (hq : q = d / (d - 1)) (hsA : s ≤ (2 * G + 2 * h * y + C + 3) * q)
    (hr : r ≤ s * l / d ^ 2 + C) : r ≤ 20 * (G / l + h * y / d + L + 1) := by sorry
