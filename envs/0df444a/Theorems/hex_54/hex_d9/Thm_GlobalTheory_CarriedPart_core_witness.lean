-- Prove2me | Theorems.hex_54.hex_d9.Thm_GlobalTheory_CarriedPart_core_witness
-- name    : GlobalTheory.CarriedPart.core_witness
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:50.134109+00:00
-- url     : https://prove2.me/theorems/54d9559a-2ab2-5093-b646-3c2df983becf
-- title:
--   Carried Part: core witness
-- statement:
--   The Carried Part construction uses the core witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGoodRationalEigenformHittingCarriedPart.lean#L239-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGoodRationalEigenformHittingCarriedPart.lean#L239-L283

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_02.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsEqOfSameEigensystemThetaAdjointStatement
import Definitions.hex_a9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperatorsStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelVectorGoodTypeStableSubspace
import Definitions.hex_08.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodFormsBaseLevelIffGoodProjection
import Definitions.hex_91.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeComplexPointsLevelFormsEqGoodForms
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_59.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodRationalEigenformHittingCarriedPart
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CarriedPart
variable {D : D7}
open Formalism.L2.Col
variable {K V Hv Hw I ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [NormedAddCommGroup Hv] [InnerProductSpace ℂ Hv] [FiniteDimensional ℂ Hv]
  [NormedAddCommGroup Hw] [InnerProductSpace ℂ Hw] [FiniteDimensional ℂ Hw] {σ : K →+* ℂ}

theorem GlobalTheory.CarriedPart.core_witness (j : V →ₛₗ[σ] Hv) (θ : Hv →ₗ[ℂ] Hw)
    (hli : ∀ (n : ℕ) (v : Fin n → V), LinearIndependent K v → LinearIndependent ℂ fun i => j (v i))
    (op : I → Module.End K V) (T : I → Module.End ℂ Hv) (S : I → Module.End ℂ Hw) (hint : ∀ i x, j (op i x) = T i (j x))
    (hc : PairComm op) (hs : SplitOver op) (Gd : Submodule K V) (hG : ∀ i, ∀ x ∈ Gd, op i x ∈ Gd)
    (hTn : ∀ i, Commute (T i) (LinearMap.adjoint (T i))) (hθS : ∀ i y, θ (T i y) = S i (θ y))
    (Wp : ι → Submodule ℂ Hw) (lab : ι → I → ℂ) (hSev : ∀ c i, ∀ v ∈ Wp c, S i v = lab c i • v)
    (hSadj : ∀ c i, ∀ v ∈ Wp c, ∃ ν : ℂ, LinearMap.adjoint (S i) v = ν • v)
    (hTy : ∀ c i, ∀ w ∈ Wp c, T i (LinearMap.adjoint θ w) = lab c i • LinearMap.adjoint θ w)
    (horth : ∀ c c', Wp c ≠ Wp c' → ∀ x ∈ Wp c, ∀ x' ∈ Wp c', ⟪x, x'⟫_ℂ = 0) (hsup : ∀ y, θ y ∈ ⨆ c, Wp c)
    (hsep : ∀ c c', ∀ w ∈ Wp c, ∀ w' ∈ Wp c', LinearMap.adjoint θ w ≠ 0 → LinearMap.adjoint θ w' ≠ 0 → lab c = lab c' → Wp c = Wp c')
    (c : ι) {w : Hw} (hw : w ∈ Wp c) (hyS : LinearMap.adjoint θ w ∈ Submodule.span ℂ (j '' (Gd : Set V)))
    (hy : θ (LinearMap.adjoint θ w) ≠ 0) :
    ∃ (sy : I → K) (x : V), x ∈ Gd ∧ (∀ i, op i x = sy i • x) ∧ θ (j x) ∈ Wp c ∧ θ (j x) ≠ 0 ∧ lab c = fun i => σ (sy i) := by sorry
