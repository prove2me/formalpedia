-- Prove2me | Theorems.hex_d2.hex_47.Thm_GlobalTheory_Mum_TensRosMove_rosati_alg
-- name    : GlobalTheory.Mum.TensRosMove.rosati_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:33:10.985496+00:00
-- url     : https://prove2.me/theorems/d24795e2-f2b1-59de-81ce-e449ccd3f174
-- title:
--   Tens Ros Move: rosati alg
-- statement:
--   The Tens Ros Move construction uses the rosati alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiValueTensorDataTransportLambdaBundle.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiValueTensorDataTransportLambdaBundle.lean#L24-L31

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_01.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtRelVIff
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedRosatiGeneratorValuesMoveAlongIso
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_67.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiValueTensorDataTransportLambdaBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensRosMove

theorem GlobalTheory.Mum.TensRosMove.rosati_alg {U : Type} [CommGroup U] (g : Fin 6 → U) (u : U) :
    (∏ k, g k ^ rosatiε k) * u * (g 1 * g 2 * g 3) = u * (g 0 * g 4 * g 5) := by sorry
