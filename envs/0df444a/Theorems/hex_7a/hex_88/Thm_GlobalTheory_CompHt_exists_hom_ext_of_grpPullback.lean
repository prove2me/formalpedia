-- Prove2me | Theorems.hex_7a.hex_88.Thm_GlobalTheory_CompHt_exists_hom_ext_of_grpPullback
-- name    : GlobalTheory.CompHt.exists_hom_ext_of_grpPullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:38:00.38248+00:00
-- url     : https://prove2.me/theorems/7a88c3c4-2f5a-5c7f-a318-4ce6f0353e5a
-- title:
--   Comp Ht: exists hom ext of grp Pullback
-- statement:
--   The Comp Ht construction uses the exists hom ext of grp Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomExtOfGrpPullback.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomExtOfGrpPullback.lean#L20-L38

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt

theorem GlobalTheory.CompHt.exists_hom_ext_of_grpPullback {V F : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F]
    [Algebra V F] [IsFractionRing V F] {G G' : Over (Sp V)} [GrpObj G] [GrpObj G'] (hG : IsSemiAbelian G)
    (hG' : IsSemiAbelian G') {t t' : Over (Sp F)} [GrpObj t] [GrpObj t'] {a : t.left ⟶ G.left}
    {a' : t'.left ⟶ G'.left} (ha : IsGrpPullback t G (spMap (algebraMap V F)) a)
    (ha' : IsGrpPullback t' G' (spMap (algebraMap V F)) a') (β : t ⟶ t') [IsMonHom β] :
    ∃ f : G ⟶ G', IsMonHom f ∧ a ≫ f.left = β.left ≫ a' := by sorry
