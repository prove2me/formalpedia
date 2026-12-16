-- Prove2me | Theorems.hex_d1.hex_f8.Thm_GlobalTheory_Mum_ClosureDescent_exists_uniTrait_of_fib
-- name    : GlobalTheory.Mum.ClosureDescent.exists_uniTrait_of_fib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:25:19.055623+00:00
-- url     : https://prove2.me/theorems/d1f8a38f-9022-5aa4-a26a-c52f3940b350
-- title:
--   Closure Descent: exists uni Trait of fib
-- statement:
--   The Closure Descent construction uses the exists uni Trait of fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L333-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L333-L378

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackFractionFieldFiniteLocalExt
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTraitDescentFiniteExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ClosureDescent
open GlobalTheory.ThetaDescent

theorem GlobalTheory.Mum.ClosureDescent.exists_uniTrait_of_fib {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R)
    (D : DegData R (maximalIdeal R)) {W : Type} [CommRing W] [IsDomain W] [IsLocalRing W] (hW : GlobalTheory.LN.CDvr W)
    (φ : R →+* W) (hφ : Function.Injective φ) [IsLocalHom φ] (D' : DegData W (maximalIdeal W)) (G' : Over (Sp W))
    [GrpObj G'] [IsCommMonObj G'] (A' : PolAV (Sp (FractionRing W))) (hD' : IsPullDeg φ D.toPre D'.toPre)
    (hG' : IsSemiAbelian G') (U' : Unif (maximalIdeal W) D' A' G') {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] [IsAlgClosed Ω]
    (α : FractionRing R →+* Ω₀) (hα : α.IsIntegral) (β : FractionRing W →+* Ω) (hβ : β.IsIntegral)
    (A₀ : PolAV (Sp Ω₀)) (e₀ : Ω₀ →+* Ω) (he₀ : ∀ r, e₀ (α (algebraMap R _ r)) = β (algebraMap W _ (φ r)))
    (hS : letI := A₀.isAb.comm; GlobalTheory.ZH.HypS A₀.A A₀.L) (hI : GeomIso A₀ A' e₀ β) :
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsLocalRing R₁) (ρ : R →+* R₁)
      (D₁ : DegData R₁ (maximalIdeal R₁)) (A : PolAV (Sp (FractionRing R₁))), FinExt ρ ∧
      Nonempty (IsPullDeg ρ D.toPre D₁.toPre) ∧ (letI := A.isAb.comm; GlobalTheory.ZH.HypS A.A A.L) ∧ UniTrait D₁.toPre A := by sorry
