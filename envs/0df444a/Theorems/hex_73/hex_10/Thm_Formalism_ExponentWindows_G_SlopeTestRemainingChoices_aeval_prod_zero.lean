-- Prove2me | Theorems.hex_73.hex_10.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_prod_zero
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_prod_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:28:59.406468+00:00
-- url     : https://prove2.me/theorems/7310c923-f25d-57ac-9f31-b23ca01a39ed
-- title:
--   Slope Test Remaining Choices: aeval prod zero
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval prod zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L869-L874
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L869-L874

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
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_prod_zero (T : Module.End LL W) (N : ℕ) (I : Finset ℤ) (c : ℤ → LL) (i : ℤ) (hi : i ∈ I)
    (hT : T ^ N = algebraMap LL (Module.End LL W) (c i)) :
    Polynomial.aeval T (∏ j ∈ I, ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c j))) = 0 := by sorry
