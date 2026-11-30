-- Prove2me | Theorems.hex_9c.hex_8a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sum
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:27:11.727899+00:00
-- url     : https://prove2.me/theorems/9c8a960b-f1a6-4ded-b3d8-0cbb67771c84
-- title:
--   Slope Test Remaining Choices: cf sum
-- statement:
--   The Slope Test Remaining Choices construction uses the cf sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L316-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L316-L317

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_sum {ι : Type*} (s : Finset ι) (F : ι → Amb LL Ks D) (i : ℤ) :
    cf (∑ k ∈ s, F k) i = ∑ k ∈ s, cf (F k) i := by sorry
