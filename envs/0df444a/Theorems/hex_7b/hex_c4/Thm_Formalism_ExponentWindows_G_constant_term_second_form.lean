-- Prove2me | Theorems.hex_7b.hex_c4.Thm_Formalism_ExponentWindows_G_constant_term_second_form
-- name    : Formalism.ExponentWindows.G.constant_term_second_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:28.674705+00:00
-- url     : https://prove2.me/theorems/7bc4ca19-45fe-4f66-8716-8b2403b5ac4d
-- title:
--   G: constant term second form
-- statement:
--   The G construction uses the constant term second form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L1090-L1109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L1090-L1109

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices

theorem Formalism.ExponentWindows.G.constant_term_second_form : KillingPolynomialValuationBound := by sorry
