-- Prove2me | Theorems.hex_4b.hex_27.Thm_GlobalTheory_T_essFiniteType_of_localRingOfVarietyPoint
-- name    : GlobalTheory.T.essFiniteType_of_localRingOfVarietyPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:27:48.224978+00:00
-- url     : https://prove2.me/theorems/4b279f1d-98e6-520a-84f9-04c98168b54f
-- title:
--   T: ess Finite Type of local Ring Of Variety Point
-- statement:
--   The T construction uses the ess Finite Type of local Ring Of Variety Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssFiniteTypeOfLocalRingOfVarietyPointStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssFiniteTypeOfLocalRingOfVarietyPointStatement.lean#L13-L15

import Mathlib
import Definitions.hex_60.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalRingOfVarietyPoint
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_90.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalRingOfVarietyPointStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.essFiniteType_of_localRingOfVarietyPoint : ∀ {K : Type} [Field K] [Algebra ℂ K] (R : Subring K),
  IsLocModel (algebraMap ℂ K) R → Algebra.EssFiniteType ℂ K := by sorry
