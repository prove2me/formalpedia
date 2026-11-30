-- Prove2me | Theorems.hex_bb.hex_6e.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_complete
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.cp_complete
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:32:14.681193+00:00
-- url     : https://prove2.me/theorems/bb6ef846-b8e5-58c9-8961-ac226d9c8284
-- title:
--   Good Places Alt: cp complete
-- statement:
--   The Good Places Alt construction uses the cp complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L1343-L1386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L1343-L1386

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.cp_complete (l : O) (hO : IsAdicComplete (Ideal.span {l}) O) {M : Type}
    [AddCommGroup M] [Module (PowerSeries O) M] {r : ℕ}
    (Φ : M ≃ₗ[PowerSeries O] (Fin r → PowerSeries O)) :
    IsAdicComplete (Ideal.span {C l, X} : Ideal (PowerSeries O)) M := by sorry
