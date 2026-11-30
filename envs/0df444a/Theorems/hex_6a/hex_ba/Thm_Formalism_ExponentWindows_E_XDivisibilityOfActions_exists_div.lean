-- Prove2me | Theorems.hex_6a.hex_ba.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_exists_div
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.exists_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:21.731508+00:00
-- url     : https://prove2.me/theorems/6aba1451-5d3c-5714-829a-45b9f123841f
-- title:
--   XDivisibility Of Actions: exists div
-- statement:
--   The XDivisibility Of Actions construction uses the exists div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L451-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L451-L477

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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.exists_div (hΛ : Function.Bijective fun v : V => Λ • v) :
    ∃ θ : ↥(L.pull (c - (ell : ZMod n)) ell) →ₗ[PowerSeries O] ↥(L.W c ell Λ),
      (∀ p, Λ • ((θ p : ↥(L.W c ell Λ)) : V) = (p : V)) ∧
      ∀ w : ↥(L.W c ell Λ), ∀ hw : Λ • (w : V) ∈ L.pull (c - (ell : ZMod n)) ell,
        θ ⟨Λ • (w : V), hw⟩ = w := by sorry
