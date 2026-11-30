-- Prove2me | Theorems.hex_52.hex_4c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_iter
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_iter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:25:52.632038+00:00
-- url     : https://prove2.me/theorems/524c7c0c-4122-55f2-9836-23b0a3f56dc4
-- title:
--   Slope Test Remaining Choices: cf iter
-- statement:
--   The Slope Test Remaining Choices construction uses the cf iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L372-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L372-L378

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_iter (Lev : Level LL Ks Δ) (k : ℕ) (f : Amb LL Ks D) (i : ℤ) :
    cf ((⇑(Lev.γ (D := D)))^[k] f) i = (Ti Lev D i ^ k) (cf f i) := by sorry
