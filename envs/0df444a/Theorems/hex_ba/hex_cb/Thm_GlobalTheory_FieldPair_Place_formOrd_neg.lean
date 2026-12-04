-- Prove2me | Theorems.hex_ba.hex_cb.Thm_GlobalTheory_FieldPair_Place_formOrd_neg
-- name    : GlobalTheory.FieldPair.Place.formOrd_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:26.524827+00:00
-- url     : https://prove2.me/theorems/bacb8e2a-93cc-5299-a06b-35ddea3a6648
-- title:
--   Place: form Ord neg
-- statement:
--   The Place construction uses the form Ord neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceDiscKaehlerWedgePermNeg.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceDiscKaehlerWedgePermNeg.lean#L30-L35

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_b3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceDiscKaehlerWedgePermNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Place
variable {k K : Type} [Field k] [Field K] {c : k →+* K} (E : Place c) {n : ℕ}

theorem GlobalTheory.FieldPair.Place.formOrd_neg (η : Forms c n) : E.formOrd (-η) = E.formOrd η := by sorry
