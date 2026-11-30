-- Prove2me | Theorems.hex_4e.hex_65.Thm_Formalism_ExponentWindows_G_graded_fourth_first_estimate
-- name    : Formalism.ExponentWindows.G.graded_fourth_first_estimate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:31:24.713358+00:00
-- url     : https://prove2.me/theorems/4e65369c-6d1e-4155-bee3-9b78c2943a6d
-- title:
--   G: graded fourth first estimate
-- statement:
--   The G construction uses the graded fourth first estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L770-L772
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L770-L772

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

theorem Formalism.ExponentWindows.G.graded_fourth_first_estimate : ExistsConstOfInvariantMod := by sorry
