-- Prove2me | Theorems.hex_9d.hex_51.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_second_window_abs_le
-- name    : Formalism.ExponentWindows.E.JumpSetWindowBounds.second_window_abs_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:34:07.445427+00:00
-- url     : https://prove2.me/theorems/9d51ee59-b3de-5d19-8275-af09255c2253
-- title:
--   Jump Set Window Bounds: second window abs le
-- statement:
--   The Jump Set Window Bounds construction uses the second window abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L99-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L99-L110

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries

theorem Formalism.ExponentWindows.E.JumpSetWindowBounds.second_window_abs_le {k : Kind} {g b Sz hh : ℕ} {i : ℤ} (hg : g ≤ hh) (hb : k ≠ Kind.thin → b + Sz ≤ hh)
    (hi : i ∈ win2 k g b) : |i| ≤ ((2 * hh : ℕ) : ℤ) := by sorry
