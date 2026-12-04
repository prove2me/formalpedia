-- Prove2me | Theorems.hex_ce.hex_44.Thm_GlobalTheory_FieldPair_Place_exists_centre_of_isPrimeOf
-- name    : GlobalTheory.FieldPair.Place.exists_centre_of_isPrimeOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:29.769705+00:00
-- url     : https://prove2.me/theorems/ce442982-2133-58af-b62c-b0996b4b3ade
-- title:
--   Place: exists centre of is Prime Of
-- statement:
--   The Place construction uses the exists centre of is Prime Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocal.lean#L25-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocal.lean#L25-L62

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_05.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceIsPrimeOfOfHeightOneNormalLocalModelStatement
import Definitions.hex_e2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocal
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
open GlobalTheory GlobalTheory.FieldPair

theorem GlobalTheory.FieldPair.Place.exists_centre_of_isPrimeOf : ∀ {L : Type} [Field L] (cL : ℂ →+* L) (T : Subring L) (P : Place cL), P.IsPrimeOf T →
    ∃ q : Ideal T, q.IsPrime ∧ q.height = 1 ∧ ∀ t : T, t ≠ 0 → (P.ord (t : L) = 0 ↔ t ∉ q) := by sorry
