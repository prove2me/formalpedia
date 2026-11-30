-- Prove2me | Theorems.hex_59.hex_88.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_zero
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.Ti_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:26:47.082124+00:00
-- url     : https://prove2.me/theorems/59883bd5-bad9-463f-ae01-39de52c9c1fc
-- title:
--   Slope Test Remaining Choices: Ti zero
-- statement:
--   The Slope Test Remaining Choices construction uses the Ti zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L417-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L417-L417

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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.Ti_zero (Lev : Level LL Ks Δ) : Ti Lev D 0 = tD D Lev.σ := by sorry
