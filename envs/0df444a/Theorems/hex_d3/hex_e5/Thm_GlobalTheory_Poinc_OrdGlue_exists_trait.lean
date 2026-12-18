-- Prove2me | Theorems.hex_d3.hex_e5.Thm_GlobalTheory_Poinc_OrdGlue_exists_trait
-- name    : GlobalTheory.Poinc.OrdGlue.exists_trait
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T04:05:51.704851+00:00
-- url     : https://prove2.me/theorems/d3e581cf-cca0-5a44-a9a5-4e2e329a3547
-- title:
--   Ord Glue: exists trait
-- statement:
--   The Ord Glue construction uses the exists trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelCartierDivisorThetaSetup.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelCartierDivisorThetaSetup.lean#L61-L67

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_46.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocTuplesThetaOfAdm
import Definitions.hex_ab.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierOfOrders
import Definitions.hex_5f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallCompleteDvrDominating
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_f6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleProjectiveThetaModelOverModelStatement
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonCharacterLatticeOfGoodReductionTraitStatement
import Definitions.hex_4b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitModuliOfStalkCompleteDVRStatement
import Definitions.hex_26.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitOrdersEffectiveCartierExtendFromGenericStatement
import Definitions.hex_97.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelCartierDivisorThetaSetup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_4b.Thm_GlobalTheory_ArcLocus_exists_trait
import Theorems.hex_f5.hex_eb.Thm_GlobalTheory_ClosedPol_exists_trait
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_c9.hex_31.Thm_GlobalTheory_FrameBasis_exists_trait
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_ThetaClosure_exists_trait
import Theorems.hex_c3.hex_05.Thm_GlobalTheory_TorRef_exists_trait
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrdGlue
variable {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] {M : RatModel o' Ω}
variable {g n : ℕ} {o : Type} [CommRing o] {ζ : o} {F : SFam g n ζ}

theorem GlobalTheory.Poinc.OrdGlue.exists_trait [CharZero Ω] (y₀ : Sp Ω ⟶ F.X) (x : M.Z) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (hV : IsAdicComplete (maximalIdeal V) V) (θ : M.Z.presheaf.stalk x →+* V) (hθ : Function.Injective θ) [IsLocalHom θ] :
    ∃ (T : Trait F) (f : V →+* T.V) (ξ : Sp T.V ⟶ M.Z) (γ : Ω →+* FractionRing T.V), Function.Injective f ∧ IsLocalHom f ∧
      ξ (closedPoint T.V) = x ∧ jK T.V ≫ ξ = spMap γ ≫ M.pt ∧ T.y = spMap γ ≫ y₀ ∧
      ∀ a, γ (M.stalkHom x a) = algebraMap T.V (FractionRing T.V) (f (θ a)) := by sorry
