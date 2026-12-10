-- Prove2me | Theorems.hex_9a.hex_06.Thm_P2M_GlobalTheory_PtExt_nonempty___of_isLB_49aca5eca1bc
-- name    : P2M_GlobalTheory_PtExt_nonempty___of_isLB_49aca5eca1bc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:01:59.453083+00:00
-- url     : https://prove2.me/theorems/9a068046-e88a-5b9d-81b7-4cd8bfd4e786
-- title:
--   P2 M Global Theory Pt Ext nonempty   of is LB 49aca5eca1bc: P2 M Global Theory Pt Ext nonempty   of is LB 49aca5eca1bc
-- statement:
--   The P2 M Global Theory Pt Ext nonempty   of is LB 49aca5eca1bc construction uses the P2 M Global Theory Pt Ext nonempty   of is LB 49aca5eca1bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsChartChoiceForPointsOfNontrivial.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsChartChoiceForPointsOfNontrivial.lean#L13-L20

import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_b2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsChartChoiceForPointsOfNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt

theorem P2M_GlobalTheory_PtExt_nonempty___of_isLB_49aca5eca1bc (R : Type) [CommRing R] [Nontrivial R] (A B : Over (Sp R)) [GrpObj A] [GrpObj B]
    (P : LB (A ⊗ B).left) (hP : P.IsLB) : Nonempty P.ι := by sorry

alias «GlobalTheory».«PtExt».«nonempty_ι_of_isLB» := P2M_GlobalTheory_PtExt_nonempty___of_isLB_49aca5eca1bc
