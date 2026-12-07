-- Prove2me | Theorems.hex_6c.hex_d0.Thm_GlobalTheory_CarriedPart_witness_real
-- name    : GlobalTheory.CarriedPart.witness_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:22:53.902047+00:00
-- url     : https://prove2.me/theorems/6cd0a62e-8374-5ca9-ae3c-78c5efb87076
-- title:
--   Carried Part: witness real
-- statement:
--   The Carried Part construction uses the witness real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGoodRationalEigenformHittingCarriedPart.lean#L341-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGoodRationalEigenformHittingCarriedPart.lean#L341-L400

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
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000
open Formalism.L2.Col

theorem GlobalTheory.CarriedPart.witness_real {I : Type} (R : RealDat D A Ks) (F : Face D A) (hCore : Core R F) (hSch : SchurAll R)
    (hirr : ∀ χ ∈ A.X, IsAbsIrrChar χ) (hG : GoodGeneric A.X F.P0 F.ψ0⁻¹)
    (SF : Finset (HeightOneSpectrum (𝓞 D.host.F))) (hSF : IsSF R SF) (j : Fin D.R.m)
    (op : I → Module.End D.what₂.LL (A.fam.L j A.μ0).S.Forms) (pl : I → Pl D.host.E) (cV cW : I → List ℤ →₀ ℂ)
    (hgood : ∀ i, Good R A.μ0 (pl i)) (hmat : ∀ i, MatchW R j A.μ0 (pl i) (cV i) (cW i))
    (hop : ∀ h, IsOpsV R j A.μ0 h → ∀ i x, R.jV j A.μ0 (op i x) = h (pl i) (cV i) (R.jV j A.μ0 x))
    (hc : PairComm op) (hs : SplitOver op) (Gd : Submodule D.what₂.LL (A.fam.L j A.μ0).S.Forms)
    (hGd : ∀ i, ∀ x ∈ Gd, op i x ∈ Gd)
    (hsep : ∀ c c', ∀ w ∈ Wcc R SF j c, ∀ w' ∈ Wcc R SF j c', LinearMap.adjoint (R.thG j A.μ0) w ≠ 0 →
      LinearMap.adjoint (R.thG j A.μ0) w' ≠ 0 → labW j pl cW c = labW j pl cW c' → Wcc R SF j c = Wcc R SF j c')
    (c : Pl D.host.E → List ℤ → ℂ) (hne : Wcc R SF j c ≠ ⊥)
    (hup : ∀ w, (R.HW j _).e w ∈ R.Wat j (sg0 D A) (R.levL F false (sg0 D A)) →
      LinearMap.adjoint (R.thG j A.μ0) w ∈ Submodule.span ℂ (R.jV j A.μ0 '' (Gd : Set (A.fam.L j A.μ0).S.Forms)))
    (hlam : ∃ l : ℂ, l ≠ 0 ∧ ∀ w ∈ Wcc R SF j c, R.thG j A.μ0 (LinearMap.adjoint (R.thG j A.μ0) w) = l • w) :
    ∃ (sy : I → D.what₂.LL) (x : (A.fam.L j A.μ0).S.Forms), x ∈ Gd ∧ (∀ i, op i x = sy i • x) ∧
      R.thG j A.μ0 (R.jV j A.μ0 x) ∈ Wcc R SF j c ∧ R.thG j A.μ0 (R.jV j A.μ0 x) ≠ 0 ∧
      labW j pl cW c = fun i => D.what₂.embLL (sy i) := by sorry
