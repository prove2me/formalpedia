-- Prove2me | Theorems.hex_61.hex_f3.Thm_GlobalTheory_PtExt_SurjD_cohom_of_cob
-- name    : GlobalTheory.PtExt.SurjD.cohom_of_cob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:01:13.497721+00:00
-- url     : https://prove2.me/theorems/61f38906-c307-589f-aa2f-da61340fa435
-- title:
--   Surj D: cohom of cob
-- statement:
--   The Surj D construction uses the cohom of cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleSpecProdAbelianCohomologousSumMul.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleSpecProdAbelianCohomologousSumMul.lean#L31-L43

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_9e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCochainPullbackBaseChangeCocycleCoboundaryWStatement
import Definitions.hex_f7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeSpecAlgebraProdStatement
import Definitions.hex_a9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointwiseCoboundaryOfPullbackBaseChangeIsIsoStatement
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangePullSumMulPointValueEqStatement
import Definitions.hex_c3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamFreeHodgeSequenceBaseChangeStatement
import Definitions.hex_f8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnTrivialThickeningsAdditiveLiStatement
import Definitions.hex_48.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleCohomologousOfDeRhamSurjective
import Definitions.hex_74.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToH1StructureSurjectiveAbelian
import Definitions.hex_82.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtAlgCompRight
import Definitions.hex_2a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEq
import Definitions.hex_ee.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleSpecProdAbelianCohomologousSumMul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.SurjD

theorem GlobalTheory.PtExt.SurjD.cohom_of_cob {R : Type} [CommRing R] {X : Over (Sp R)} {K : Type} {W : K → X.left.Opens}
    {u a b c : Fn1 X} (h : Cohom W u a) (k : Fn0 X) (hk : IsCob W c k)
    (ha : ∀ (D : Type) [CommRing D] [Algebra R D] (D' : Type) [CommRing D'] [Algebra R D']
      (φ : D →ₐ[R] D') (x : Pt X D), a D D' φ x = c D D' φ x + b D D' φ x) : Cohom W u b := by sorry
