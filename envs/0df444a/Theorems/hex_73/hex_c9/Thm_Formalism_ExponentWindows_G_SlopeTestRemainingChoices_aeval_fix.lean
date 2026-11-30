-- Prove2me | Theorems.hex_73.hex_c9.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_fix
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:31:27.95378+00:00
-- url     : https://prove2.me/theorems/73c9d4f3-e627-4f90-ada1-962d900c945f
-- title:
--   Slope Test Remaining Choices: aeval fix
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L485-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L485-L495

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
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_fix {W : Type} [AddCommGroup W] [Module LL W] (T : Module.End LL W) (v : W)
    (h : T v = v) (P : Polynomial LL) : Polynomial.aeval T P v = P.eval 1 • v := by sorry
