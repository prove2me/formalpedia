-- Prove2me | Theorems.hex_8c.hex_25.Thm_P2M_GlobalTheory_ChTor_unitOn_mul__13d379126316
-- name    : P2M_GlobalTheory_ChTor_unitOn_mul__13d379126316
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:35:50.117777+00:00
-- url     : https://prove2.me/theorems/8c251723-1007-5427-8c06-df79d4744204
-- title:
--   P2 M Global Theory Ch Tor unit On mul  13d379126316: P2 M Global Theory Ch Tor unit On mul  13d379126316
-- statement:
--   The P2 M Global Theory Ch Tor unit On mul  13d379126316 construction uses the P2 M Global Theory Ch Tor unit On mul  13d379126316 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsWeilFunction.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsWeilFunction.lean#L22-L23

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Statements_ChartPoints_ChartPt
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsWeilFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChTor
open GlobalTheory GlobalTheory.ChTor

theorem P2M_GlobalTheory_ChTor_unitOn_mul__13d379126316 {R : Type} [CommRing R] (u v : Rˣ) : unitOn (u * v) = unitOn u * unitOn v := by sorry

alias «GlobalTheory».«ChTor».«unitOn_mul'» := P2M_GlobalTheory_ChTor_unitOn_mul__13d379126316
