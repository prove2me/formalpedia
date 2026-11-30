-- Prove2me | Theorems.hex_ce.hex_1c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pAct_sub
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pAct_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:27:02.208603+00:00
-- url     : https://prove2.me/theorems/ce1cd01c-8f5e-422c-8d3c-23bdce9f5b54
-- title:
--   Slope Test Remaining Choices: p Act sub
-- statement:
--   The Slope Test Remaining Choices construction uses the p Act sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L479-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L479-L483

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pAct_sub (Lev : Level LL Ks Δ) (P : Polynomial LL) (f g : Amb LL Ks D) :
    Lev.pAct P (f - g) = Lev.pAct P f - Lev.pAct P g := by sorry
