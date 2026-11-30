-- Prove2me | Theorems.hex_5a.hex_03.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fixed_const
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fixed_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:28:44.756048+00:00
-- url     : https://prove2.me/theorems/5a03e5ae-4f9b-5e99-9476-a20962ce480d
-- title:
--   Slope Test Remaining Choices: fixed const
-- statement:
--   The Slope Test Remaining Choices construction uses the fixed const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L108-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L108-L135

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
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fixed_const (T : Set (Ks ≃ₐ[LL] Ks))
    (hT : ∀ x : Ks, (∀ τ ∈ T, τ x = x) → ∃ c : LL, algebraMap LL Ks c = x)
    (y : Ks ⊗[LL] D) (hy : ∀ τ ∈ T, tD D τ y = y) : ∃ w : D, y = (1 : Ks) ⊗ₜ[LL] w := by sorry
