-- Prove2me | Theorems.hex_6b.hex_d0.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_fr_exists
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.fr_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:42.834057+00:00
-- url     : https://prove2.me/theorems/6bd05b03-f77d-4c6f-ba09-fbd1ab371550
-- title:
--   XDivisibility Of Actions: fr exists
-- statement:
--   The XDivisibility Of Actions construction uses the fr exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L604-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L604-L627

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.fr_exists {u₁ : O} (hE : B.GammaXUnitShape u₁) (h9 : L.P9) (c : ZMod n) {e : V} (he : e ∈ L.N c)
    (k : ℕ) : ∃ d : ℕ → V, (∀ t, d t ∈ L.N c) ∧
      L.γ c (fr B k e d) - fr B k e d ∈ sm (X ^ (k + 1)) (L.N c) := by sorry
