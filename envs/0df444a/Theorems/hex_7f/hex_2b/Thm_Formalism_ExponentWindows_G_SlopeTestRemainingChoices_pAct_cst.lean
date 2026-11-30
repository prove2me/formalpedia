-- Prove2me | Theorems.hex_7f.hex_2b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pAct_cst
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pAct_cst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:28:14.950337+00:00
-- url     : https://prove2.me/theorems/7f2b5f87-0587-47e8-8611-a966d6e8e3c8
-- title:
--   Slope Test Remaining Choices: p Act cst
-- statement:
--   The Slope Test Remaining Choices construction uses the p Act cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L497-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L497-L507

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pAct_cst (Lev : Level LL Ks Δ) (P : Polynomial LL) (d : D) :
    Lev.pAct P (cstD Ks d) = cstD Ks (P.eval 1 • d) := by sorry
