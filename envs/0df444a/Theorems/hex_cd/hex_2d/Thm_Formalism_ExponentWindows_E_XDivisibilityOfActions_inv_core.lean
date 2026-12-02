-- Prove2me | Theorems.hex_cd.hex_2d.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_inv_core
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.inv_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:48.968792+00:00
-- url     : https://prove2.me/theorems/cd2ddc85-7163-4f3e-9ae6-ab5597165202
-- title:
--   XDivisibility Of Actions: inv core
-- statement:
--   The XDivisibility Of Actions construction uses the inv core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L376-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L376-L418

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.inv_core {ell j M g sig : ℕ} (hj : j ≤ ell) (hG : B.Good j M g) (hT : B.Trunc j M g sig)
    {i : ZMod n} {r : ℕ} {e : Fin r → V} (hI : L.Hinv i M e) (m : Fin r) :
    ∃ (K K₀ : ℕ) (Z : Fin r → PowerSeries O) (D : Fin r → V) (R : V),
      (∀ k, D k ∈ L.N i ∧ D k - B.lc ^ K₀ • e k ∈ sm X (L.N i) ∧
        L.γ i (D k) - D k ∈ sm (X ^ M) (L.N i)) ∧ R ∈ L.pull i ell ∧
      B.lc ^ sig • B.lc ^ (K + K₀) • L.phiIt i ell (e m) =
        B.lc ^ K • ∑ k, Z k • L.phiIt i ell (D k) + B.ff' ell j M g • R := by sorry
