-- Prove2me | Theorems.hex_5d.hex_35.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_sat_pull_eq
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.sat_pull_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:17.869587+00:00
-- url     : https://prove2.me/theorems/5d35d755-1899-5ead-a03f-c1e11b3b9fad
-- title:
--   Good Places Alt: sat pull eq
-- statement:
--   The Good Places Alt construction uses the sat pull eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L472-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L472-L492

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
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.sat_pull_eq {c : ZMod n} {k r : ℕ} {e : Fin r → V}
    (he : Submodule.span (PowerSeries O) (Set.range e) = L.N c) :
    L.pull c k = Submodule.span (PowerSeries O) (Set.range fun a => L.phiIt c k (e a)) := by sorry
