-- Prove2me | Theorems.hex_cb.hex_a9.Thm_Formalism_ExponentWindows_G_graded_pieces_finite
-- name    : Formalism.ExponentWindows.G.graded_pieces_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:31:31.307726+00:00
-- url     : https://prove2.me/theorems/cba971d4-2ea5-4f73-845b-ae19e6be5879
-- title:
--   G: graded pieces finite
-- statement:
--   The G construction uses the graded pieces finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L694-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L694-L708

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

theorem Formalism.ExponentWindows.G.graded_pieces_finite : KillingPolynomialFinite := by sorry
