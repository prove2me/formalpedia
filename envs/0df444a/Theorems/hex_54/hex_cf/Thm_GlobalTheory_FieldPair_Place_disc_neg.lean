-- Prove2me | Theorems.hex_54.hex_cf.Thm_GlobalTheory_FieldPair_Place_disc_neg
-- name    : GlobalTheory.FieldPair.Place.disc_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:16.934574+00:00
-- url     : https://prove2.me/theorems/54cf7168-46e4-5695-a379-9e23b8f68684
-- title:
--   Place: disc neg
-- statement:
--   The Place construction uses the disc neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceDiscKaehlerWedgePermNeg.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceDiscKaehlerWedgePermNeg.lean#L37-L38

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

theorem GlobalTheory.FieldPair.Place.disc_neg (η : Forms c n) (φ : K →₀ ℚ) : E.disc (-η) φ = E.disc η φ := by sorry
