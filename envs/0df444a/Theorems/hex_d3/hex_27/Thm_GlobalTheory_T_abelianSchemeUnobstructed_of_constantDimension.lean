-- Prove2me | Theorems.hex_d3.hex_27.Thm_GlobalTheory_T_abelianSchemeUnobstructed_of_constantDimension
-- name    : GlobalTheory.T.abelianSchemeUnobstructed_of_constantDimension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:01:22.184577+00:00
-- url     : https://prove2.me/theorems/d3271321-a13e-5b84-8f89-50a873fc59a2
-- title:
--   T: abelian Scheme Unobstructed of constant Dimension
-- statement:
--   The T construction uses the abelian Scheme Unobstructed of constant Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeUnobstructedOfConstantDimensionStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeUnobstructedOfConstantDimensionStatement.lean#L12-L13

import Mathlib
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeUnobstructedOfConstantDimension
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_51.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeUnobstructedOfConstantDimensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianSchemeUnobstructed_of_constantDimension : UnobDim → GlobalTheory.Published.AbelianUnobstructed := by sorry
