-- Prove2me | Theorems.hex_7d.hex_03.Thm_Formalism_ExponentWindows_G_polynomial_action_constant
-- name    : Formalism.ExponentWindows.G.polynomial_action_constant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:31:43.687244+00:00
-- url     : https://prove2.me/theorems/7d039c23-302d-4bc5-b4ef-71740be33613
-- title:
--   G: polynomial action constant
-- statement:
--   The G construction uses the polynomial action constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L766-L768
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L766-L768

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

theorem Formalism.ExponentWindows.G.polynomial_action_constant : PActConst := by sorry
