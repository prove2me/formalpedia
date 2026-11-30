-- Prove2me | Theorems.hex_b7.hex_c7.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_phi_iterate_mem_lattice
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.phi_iterate_mem_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:47.086168+00:00
-- url     : https://prove2.me/theorems/b7c7dfb1-0221-5d18-89dd-152c09942504
-- title:
--   Good Places Alt: phi iterate mem lattice
-- statement:
--   The Good Places Alt construction uses the phi iterate mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L188-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L188-L203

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

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.phi_iterate_mem_lattice {c : ZMod n} {j G : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ j → L.P5M (c + (k : ZMod n)) G) (k : ℕ) (hk : k ≤ j) {v : V}
    (hv : v ∈ L.N c) :
    (∏ s ∈ Finset.range k, B.p s ^ G) • L.phiIt c k v ∈ L.N (c + (k : ZMod n)) := by sorry
