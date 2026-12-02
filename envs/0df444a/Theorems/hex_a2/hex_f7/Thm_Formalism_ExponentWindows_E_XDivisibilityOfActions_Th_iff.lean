-- Prove2me | Theorems.hex_a2.hex_f7.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_Th_iff
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.Th_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:34:16.599246+00:00
-- url     : https://prove2.me/theorems/a2f791f4-c8cd-53dd-ba41-eae43b8f3b2c
-- title:
--   XDivisibility Of Actions: Th iff
-- statement:
--   The XDivisibility Of Actions construction uses the Th iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L187-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L187-L199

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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.Th_iff (hU : S.UnitsAt) {s : ℕ} (hs : s < ell) (g : ℕ) (e : S.Lv) :
    B.Th ell g • e ∈ S.Nl s ↔ B.p s ^ g • e ∈ S.Nl s := by sorry
