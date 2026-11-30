-- Prove2me | Theorems.hex_8f.hex_20.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_prod_split
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.prod_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:16.363977+00:00
-- url     : https://prove2.me/theorems/8f205bf9-24ee-5654-939a-ef1d17a703fe
-- title:
--   Good Places Alt: prod split
-- statement:
--   The Good Places Alt construction uses the prod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L175-L180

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

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.prod_split (p : ℕ → PowerSeries O) (k : ℕ) (e e' : ℕ → ℕ) (h : ∀ s < k, e s ≤ e' s) :
    ∏ s ∈ Finset.range k, p s ^ e' s =
      (∏ s ∈ Finset.range k, p s ^ (e' s - e s)) * ∏ s ∈ Finset.range k, p s ^ e s := by sorry
