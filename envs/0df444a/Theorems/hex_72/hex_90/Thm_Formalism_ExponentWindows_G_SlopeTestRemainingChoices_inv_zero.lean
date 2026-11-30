-- Prove2me | Theorems.hex_72.hex_90.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_inv_zero
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.inv_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:25:58.872942+00:00
-- url     : https://prove2.me/theorems/72905a97-e12c-5a51-b5b1-6f60e6b7698f
-- title:
--   Slope Test Remaining Choices: inv zero
-- statement:
--   The Slope Test Remaining Choices construction uses the inv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L535-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L535-L539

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.inv_zero (Lev : Level LL Ks Δ) (f : Amb LL Ks D) (h : Lev.Inv f) (j : Δ) :
    tD D (Lev.τ j) (cf f 0) = cf f 0 := by sorry
