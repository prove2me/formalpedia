-- Prove2me | Theorems.hex_74.hex_40.Thm_GlobalTheory_PtExt_OrthPt_sm_parCov
-- name    : GlobalTheory.PtExt.OrthPt.sm_parCov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:10:44.366373+00:00
-- url     : https://prove2.me/theorems/74407c59-d2e3-5c5c-b988-484a87b22953
-- title:
--   Orth Pt: sm par Cov
-- statement:
--   The Orth Pt construction uses the sm par Cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfMemHodgeFiltration.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfMemHodgeFiltration.lean#L35-L44

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_2a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEq
import Definitions.hex_71.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeBaseChangeRigid
import Definitions.hex_15.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCobWholeOfIsCobCover
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulHodgeFilEqZeroOfDeRhamCoboundaryStatement
import Definitions.hex_52.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParCocIsCoc
import Definitions.hex_a3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParCocSpOver
import Definitions.hex_82.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtAlgCompRight
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleSpecProdAbelianCohomologousSumMulStatement
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseCocycleOnCoverExtendsUpToCoboundaryStatement
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfMemHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.OrthPt
variable {R : Type} [CommRing R]

theorem GlobalTheory.PtExt.OrthPt.sm_parCov {A B : Over (Sp R)} {K : Type} {W : K → (A ⊗ B).left.Opens}
    {D D' E : Type} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] [CommRing E] [Algebra R E]
    (φ : D →ₐ[R] D') (x : Pt A D) (z : Pt (SpAlg R D' ⊗ B) E) (h : Sm (parCov W (spOver φ ≫ x)) z) :
    Sm (parCov W x) (z ≫ spOver φ ▷ B) := by sorry
