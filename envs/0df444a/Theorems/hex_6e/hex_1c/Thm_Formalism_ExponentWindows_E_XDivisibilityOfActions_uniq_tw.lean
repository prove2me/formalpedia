-- Prove2me | Theorems.hex_6e.hex_1c.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_uniq_tw
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.uniq_tw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:25.863165+00:00
-- url     : https://prove2.me/theorems/6e1cd7ca-6b1a-548d-b2e7-86fb57e9e5b2
-- title:
--   XDivisibility Of Actions: uniq tw
-- statement:
--   The XDivisibility Of Actions construction uses the uniq tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L643-L698
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L643-L698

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.uniq_tw {u₁ : O} (hE : B.GammaXUnitShape u₁) (h9 : L.P9) (c : ZMod n) {r : ℕ}
    (G₁ : Fin r → Fin r → PowerSeries O) (M : ℕ) (δ : Fin r → V)
    (h1 : ∀ m, δ m ∈ sm X (L.N c))
    (h2 : ∀ m, L.γ c (δ m) - (δ m + (X : PowerSeries O) • ∑ l, G₁ m l • δ l) ∈
      sm (X ^ M) (L.N c)) :
    ∃ K : ℕ, ∀ m, B.lc ^ K • δ m ∈ sm (X ^ M) (L.N c) := by sorry
