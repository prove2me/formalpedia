-- Prove2me | Theorems.hex_4c.hex_ee.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_polynomial_action_constant_coeff
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.polynomial_action_constant_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:26:05.077815+00:00
-- url     : https://prove2.me/theorems/4cee0257-f5d7-581f-830e-f3a73c331ece
-- title:
--   Slope Test Remaining Choices: polynomial action constant coeff
-- statement:
--   The Slope Test Remaining Choices construction uses the polynomial action constant coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L608-L615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L608-L615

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.polynomial_action_constant_coeff (Lev : Level LL Ks Δ) (ℓ s E : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) (hE : s ≤ E) (JS : Finset ℤ)
    (f : Amb LL Ks D) :
    cf (Lev.pAct (PPoly Lev.u ℓ E JS) f) 0 =
      (∏ i ∈ JS.erase 0, (1 - ((Lev.u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) •
        (∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) (cf f 0)) := by sorry
