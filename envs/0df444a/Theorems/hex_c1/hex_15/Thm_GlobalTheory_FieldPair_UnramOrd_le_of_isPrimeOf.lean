-- Prove2me | Theorems.hex_c1.hex_15.Thm_GlobalTheory_FieldPair_UnramOrd_le_of_isPrimeOf
-- name    : GlobalTheory.FieldPair.UnramOrd.le_of_isPrimeOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:36.579348+00:00
-- url     : https://prove2.me/theorems/c115beca-a6b5-5ae2-b30c-606551cb17a9
-- title:
--   Unram Ord: le of is Prime Of
-- statement:
--   The Unram Ord construction uses the le of is Prime Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceOrdEqAlongEtaleTower.lean#L56-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceOrdEqAlongEtaleTower.lean#L56-L87

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapMaximalIdealEqOfFormallyUnramifiedStatement
import Definitions.hex_82.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceOrdEqAlongEtaleTower
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.UnramOrd
variable {k K : Type} [Field k] [Field K] {c : k →+* K}

theorem GlobalTheory.FieldPair.UnramOrd.le_of_isPrimeOf (E : Place c) {T : Subring K} (h : E.IsPrimeOf T) (Q : Ideal T) [hQp : Q.IsPrime]
    (hQ : Q ≠ ⊥) (hle : Q ≤ (IsLocalRing.maximalIdeal E.ring).comap (incl E h.1)) :
    (IsLocalRing.maximalIdeal E.ring).comap (incl E h.1) ≤ Q := by sorry
