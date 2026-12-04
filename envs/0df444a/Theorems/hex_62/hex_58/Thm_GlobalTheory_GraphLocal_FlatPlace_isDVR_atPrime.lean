-- Prove2me | Theorems.hex_62.hex_58.Thm_GlobalTheory_GraphLocal_FlatPlace_isDVR_atPrime
-- name    : GlobalTheory.GraphLocal.FlatPlace.isDVR_atPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:16:02.493733+00:00
-- url     : https://prove2.me/theorems/62583047-1b9f-5681-b28b-508766c3bd8b
-- title:
--   Flat Place: is DVR at Prime
-- statement:
--   The Flat Place construction uses the is DVR at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAevalDvrPlaceRingUniformiserResidueLifts.lean#L31-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAevalDvrPlaceRingUniformiserResidueLifts.lean#L31-L62

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_a9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoePolyMapX
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAevalDvrPlaceRingUniformiserResidueLifts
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.FlatPlace
open MvPolynomial

theorem GlobalTheory.GraphLocal.FlatPlace.isDVR_atPrime (m : ℕ) : IsDiscreteValuationRing
    (Localization.AtPrime (Ideal.span {(X 0 : MvPolynomial (Fin (m + 1)) ℂ)})) := by sorry
