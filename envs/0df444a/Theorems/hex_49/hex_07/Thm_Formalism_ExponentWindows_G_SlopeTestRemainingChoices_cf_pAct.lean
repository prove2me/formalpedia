-- Prove2me | Theorems.hex_49.hex_07.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_pAct
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_pAct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:32:58.413372+00:00
-- url     : https://prove2.me/theorems/4907d76f-11fc-5b5a-9c60-ea4a514fa15f
-- title:
--   Slope Test Remaining Choices: cf p Act
-- statement:
--   The Slope Test Remaining Choices construction uses the cf p Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L380-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L380-L391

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_pAct (Lev : Level LL Ks Δ) (P : Polynomial LL) (f : Amb LL Ks D) (i : ℤ) :
    cf (Lev.pAct P f) i = Polynomial.aeval (Ti Lev D i) P (cf f i) := by sorry
