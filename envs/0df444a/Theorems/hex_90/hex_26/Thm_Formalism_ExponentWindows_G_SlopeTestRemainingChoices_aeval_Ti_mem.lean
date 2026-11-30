-- Prove2me | Theorems.hex_90.hex_26.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_Ti_mem
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_Ti_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:26:25.609072+00:00
-- url     : https://prove2.me/theorems/9026d3a8-28ac-434f-ad4b-76e65a752c13
-- title:
--   Slope Test Remaining Choices: aeval Ti mem
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval Ti mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L398-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L398-L401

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_Ti_mem (Lev : Level LL Ks Δ) (i : ℤ) (X : Submodule LL D) (P : Polynomial LL)
    {v : Ks ⊗[LL] D} (hv : v ∈ X.baseChange Ks) :
    Polynomial.aeval (Ti Lev D i) P v ∈ X.baseChange Ks := by sorry
