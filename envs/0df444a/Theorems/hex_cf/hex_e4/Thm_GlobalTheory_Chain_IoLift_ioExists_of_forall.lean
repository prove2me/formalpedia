-- Prove2me | Theorems.hex_cf.hex_e4.Thm_GlobalTheory_Chain_IoLift_ioExists_of_forall
-- name    : GlobalTheory.Chain.IoLift.ioExists_of_forall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:42.266485+00:00
-- url     : https://prove2.me/theorems/cfe44497-5a1e-5d6b-bc7b-6dc99d88720d
-- title:
--   Io Lift: io Exists of forall
-- statement:
--   The Io Lift construction uses the io Exists of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralForm.lean#L450-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralForm.lean#L450-L464

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_9c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHolds
import Definitions.hex_66.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPair
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLe
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoIntertwinerSmallerFockToDiscreteSeries
import Definitions.hex_83.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivariantMapCarriesGelfandInvariantToFunction
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Definitions.hex_09.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarOfComm
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRangeMapSubtypeOfContr
import Definitions.hex_1d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerLeFinset
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InclTprodUpdate
import Definitions.hex_85.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsKActOfStable
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsIrrOfEquiv
import Definitions.hex_83.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryImage
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupportOfAdmissible
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfContr
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverKerOfDown
import Definitions.hex_64.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKerOfCoverKer
import Definitions.hex_a0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEmbeddingSkew
import Definitions.hex_59.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspGrowOfMemSpan
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignBlockDeterminantNeZeroOfMemMaxCompact
import Definitions.hex_66.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KMeanMemKFinOfCoefFam
import Definitions.hex_d7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnMulRight
import Definitions.hex_d4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ItEqSumKMean
import Definitions.hex_46.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralForm
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.PointAtPlaceHom
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
variable {M : DSModel V S} {M' : DSModel W S'}

theorem GlobalTheory.Chain.IoLift.ioExists_of_forall {G H S P Ds Dt : Type} [MeasurableSpace H] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Ds] [Module ℂ Ds] [AddCommGroup Dt] [Module ℂ Dt] {ν : Measure H} {𝓕 : Set H} {th : G → H → S → ℂ}
    {pt : P → S} {T : P →ₗ[ℂ] Ds →ₗ[ℂ] Dt} {C : Submodule ℂ (Ds →ₗ[ℂ] (H → ℂ))} {C' : Submodule ℂ (Dt →ₗ[ℂ] (G → ℂ))}
    (hint : ∀ F : C, ∀ φ v g, IntegrableOn (fun h => th g h (pt φ) * (F : Ds →ₗ[ℂ] (H → ℂ)) v h) 𝓕 ν)
    (B : P →ₗ[ℂ] Ds →ₗ[ℂ] C →ₗ[ℂ] (G → ℂ))
    (hB : ∀ φ v F, B φ v F = Lift.liftInt ν 𝓕 th (pt φ) ((F : Ds →ₗ[ℂ] (H → ℂ)) v))
    (hex : ∀ F : C, ∃ u ∈ C', ∀ φ v, u (T φ v) = B φ v F) (hun : ∀ u ∈ C', (∀ φ v, u (T φ v) = 0) → u = 0) :
    Lift.IoExists ν 𝓕 th pt T C C' := by sorry
