-- Prove2me | Theorems.hex_8a.hex_7c.Thm_GlobalTheory_EndPullNu_regular_of_pullRel
-- name    : GlobalTheory.EndPullNu.regular_of_pullRel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:22:03.525504+00:00
-- url     : https://prove2.me/theorems/8a7ce465-4690-5166-a1ce-084d07ef2c37
-- title:
--   End Pull Nu: regular of pull Rel
-- statement:
--   The End Pull Nu construction uses the regular of pull Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsPullByEndOfPullRel.lean#L382-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsPullByEndOfPullRel.lean#L382-L422

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_7b.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NuChainPf
import Definitions.hex_db.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtDone
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_52.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_Imports
import Definitions.hex_18.hex_19.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullbackValuationNormPel
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPullByEndOfPullRel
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.PullbackSections IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndPullNu
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem GlobalTheory.EndPullNu.regular_of_pullRel {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G] (hG : G.hom ≫ eSec G = 𝟙 _) (L : RigLB G)
    (f : G ⟶ G) (a b : ℕ)
    (s : LB.Sec (LB.LinComb L.L (K := Fin 1) (fun _ => pullback.fst G.hom (Out.jK V)) (fun _ => (b : ℤ))))
    (s' : LB.Sec (LB.LinComb L.L (K := Fin 1) (fun _ => pullback.fst G.hom (Out.jK V)) (fun _ => (a : ℤ))))
    (h : PullRel L f a b s s') (σ : H0 L.L b)
    (hσ : GeneratorPullback.SecScal L.L (fun _ : Fin 1 => pullback.fst G.hom (Out.jK V)) (fun _ => (b : ℤ)) s
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (b : ℤ)) σ (pullback.fst G.hom (Out.jK V)) 1) :
    ∃ σ' : H0 L.L a, GeneratorPullback.SecScal L.L (fun _ : Fin 1 => pullback.fst G.hom (Out.jK V)) (fun _ => (a : ℤ)) s'
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (a : ℤ)) σ' (pullback.fst G.hom (Out.jK V)) 1 := by sorry
