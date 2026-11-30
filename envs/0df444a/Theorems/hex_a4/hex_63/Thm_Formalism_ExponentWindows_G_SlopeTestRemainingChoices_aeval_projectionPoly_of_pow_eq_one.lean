-- Prove2me | Theorems.hex_a4.hex_63.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_projectionPoly_of_pow_eq_one
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_projectionPoly_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:29:34.351101+00:00
-- url     : https://prove2.me/theorems/a46333b2-ab40-4621-a53c-fb1ce837e356
-- title:
--   Slope Test Remaining Choices: aeval projection Poly of pow eq one
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval projection Poly of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L266-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L266-L279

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
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_projectionPoly_of_pow_eq_one (T : Module.End LL W) (u : LLˣ) (ℓ E : ℕ) (JS : Finset ℤ)
    (hT : T ^ (ℓ ^ E) = 1) (v : W) :
    Polynomial.aeval T (PPoly u ℓ E JS) v =
      (∏ i ∈ JS.erase 0, (1 - ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) •
        (∑ k ∈ Finset.range (ℓ ^ E), (T ^ k) v) := by sorry
