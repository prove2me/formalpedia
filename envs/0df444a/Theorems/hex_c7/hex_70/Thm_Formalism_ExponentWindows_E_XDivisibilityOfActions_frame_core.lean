-- Prove2me | Theorems.hex_c7.hex_70.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_frame_core
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.frame_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:40.117527+00:00
-- url     : https://prove2.me/theorems/c770aca4-571e-44ae-93b5-a9aec1b1fe33
-- title:
--   XDivisibility Of Actions: frame core
-- statement:
--   The XDivisibility Of Actions construction uses the frame core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L323-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L323-L374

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
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.frame_core {ell j M g sig : ℕ} (hj : j ≤ ell) (hT : B.Trunc j M g sig) {i : ZMod n}
    (h9 : L.GamN i) (hH : L.H i M) {e : V} (he : e ∈ L.N i) :
    ∃ (K : ℕ) (x Q R : V), x ∈ L.N i ∧ L.γ i x - x ∈ sm (X ^ M) (L.N i) ∧
      x - B.lc ^ K • e ∈ sm X (L.N i) ∧ Q ∈ L.pull i ell ∧ R ∈ L.pull i ell ∧
      B.lc ^ sig • L.phiIt i ell x = B.lc ^ K • Q + B.ff' ell j M g • R := by sorry
