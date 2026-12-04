-- Prove2me | Theorems.hex_4e.hex_9a.Thm_GlobalTheory_GraphLocal_FlatPlace_isUnit_of_ord_eq_zero
-- name    : GlobalTheory.GraphLocal.FlatPlace.isUnit_of_ord_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:16:04.289229+00:00
-- url     : https://prove2.me/theorems/4e9a5fe0-bb80-5c7b-8290-a0ab8604a164
-- title:
--   Flat Place: is Unit of ord eq zero
-- statement:
--   The Flat Place construction uses the is Unit of ord eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAevalDvrPlaceRingUniformiserResidueLifts.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAevalDvrPlaceRingUniformiserResidueLifts.lean#L72-L76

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
variable {K κ : Type} [Field K] [Field κ] [Algebra ℂ K] [Algebra ℂ κ]

theorem GlobalTheory.GraphLocal.FlatPlace.isUnit_of_ord_eq_zero {E : Place (algebraMap ℂ K)} (y : E.ring) (hy : (y : K) ≠ 0)
    (h0 : E.ord y = 0) : IsUnit y := by sorry
