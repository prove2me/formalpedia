-- Prove2me | Theorems.hex_52.hex_24.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_span
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.phiIt_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:43.867762+00:00
-- url     : https://prove2.me/theorems/52241a8c-7b2a-556b-a135-a208ac1108e9
-- title:
--   Good Places Alt: phi It span
-- statement:
--   The Good Places Alt construction uses the phi It span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L218-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L218-L228

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.phiIt_span (i : ZMod n) (k : ℕ) {t : V}
    (ht : t ∈ Submodule.span (PowerSeries O) (L.φ (i + 1) '' (L.N i : Set V))) :
    L.phiIt (i + 1) k t ∈ L.pull i (k + 1) := by sorry
