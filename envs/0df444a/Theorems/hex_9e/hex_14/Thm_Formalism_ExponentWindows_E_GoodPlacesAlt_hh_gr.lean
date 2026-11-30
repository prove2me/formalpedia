-- Prove2me | Theorems.hex_9e.hex_14.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_gr
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.hh_gr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:42:36.296619+00:00
-- url     : https://prove2.me/theorems/9e144fb8-a391-4224-b69d-c7dc0faa31e1
-- title:
--   Good Places Alt: hh gr
-- statement:
--   The Good Places Alt construction uses the hh gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L626-L650
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L626-L650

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.hh_gr {u₁ : O} (hu : ∃ a : PowerSeries O, B.γ X = X * (C u₁ + X * a)) (h9 : L.P9)
    (c : ZMod n) (r : ℕ) {x : V} (hx : x ∈ L.N c) :
    L.γ c ((X : PowerSeries O) ^ r • x) - C (u₁ ^ r) • (X : PowerSeries O) ^ r • x ∈
      sm (X ^ (r + 1)) (L.N c) := by sorry
