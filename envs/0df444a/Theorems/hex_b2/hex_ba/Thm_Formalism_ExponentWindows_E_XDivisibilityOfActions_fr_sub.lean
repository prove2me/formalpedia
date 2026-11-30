-- Prove2me | Theorems.hex_b2.hex_ba.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_fr_sub
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.fr_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:31.393049+00:00
-- url     : https://prove2.me/theorems/b2ba5b2c-c6f4-4719-a3f5-d4ec31f7394b
-- title:
--   XDivisibility Of Actions: fr sub
-- statement:
--   The XDivisibility Of Actions construction uses the fr sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L629-L641
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L629-L641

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.fr_sub (k : ℕ) (e : V) {d : ℕ → V} {S : Submodule (PowerSeries O) V}
    (hd : ∀ t, d t ∈ S) : fr B k e d - B.lc ^ hhA B.ℓ k • e ∈ sm X S := by sorry
