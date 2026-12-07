-- Prove2me | Theorems.hex_56.hex_2d.Thm_P2M_GlobalTheory_Adelic_GenericRel_eval__mul_of_isHomogeneous_068c1d378bf7
-- name    : P2M_GlobalTheory_Adelic_GenericRel_eval__mul_of_isHomogeneous_068c1d378bf7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:53:22.909744+00:00
-- url     : https://prove2.me/theorems/562db39d-aab7-56fb-9834-389bf04b7010
-- title:
--   P2 M Global Theory Adelic Generic Rel eval  mul of is Homogeneous 068c1d378bf7: P2 M Global Theory Adelic Generic Rel eval  mul of is Homogeneous 068c1d378bf7
-- statement:
--   The P2 M Global Theory Adelic Generic Rel eval  mul of is Homogeneous 068c1d378bf7 construction uses the P2 M Global Theory Adelic Generic Rel eval  mul of is Homogeneous 068c1d378bf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSystemRelationOfGenericPoint.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSystemRelationOfGenericPoint.lean#L13-L20

import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_f6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemRelationOfGenericPoint
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open AlgebraicGeometry TopologicalSpace CategoryTheory GlobalTheory.Points GlobalTheory.Twist
set_option autoImplicit false
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.GenericRel

theorem P2M_GlobalTheory_Adelic_GenericRel_eval__mul_of_isHomogeneous_068c1d378bf7 {σ R A : Type} [CommSemiring R] [CommSemiring A] (φ : R →+* A)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (c : A) (v : σ → A) :
    eval₂ φ (fun i => c * v i) p = c ^ d * eval₂ φ v p := by sorry

alias «GlobalTheory».«Adelic».«GenericRel».«eval₂_mul_of_isHomogeneous» := P2M_GlobalTheory_Adelic_GenericRel_eval__mul_of_isHomogeneous_068c1d378bf7
