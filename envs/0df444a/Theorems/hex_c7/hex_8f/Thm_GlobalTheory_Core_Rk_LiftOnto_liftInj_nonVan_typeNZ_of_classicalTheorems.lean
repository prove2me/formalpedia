-- Prove2me | Theorems.hex_c7.hex_8f.Thm_GlobalTheory_Core_Rk_LiftOnto_liftInj_nonVan_typeNZ_of_classicalTheorems
-- name    : GlobalTheory.Core.Rk.LiftOnto.liftInj_nonVan_typeNZ_of_classicalTheorems
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:08.012065+00:00
-- url     : https://prove2.me/theorems/c78f457d-8b35-52d3-9366-b0b0b168571c
-- title:
--   Lift Onto: lift Inj non Van type NZ of classical Theorems
-- statement:
--   The Lift Onto construction uses the lift Inj non Van type NZ of classical Theorems property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedHoweLiftRows.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedHoweLiftRows.lean#L32-L57

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_d5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EulerFactorFromDoublingStatement
import Definitions.hex_c5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingEulerProductFarRightOfRapidDecayUnramifiStatement
import Definitions.hex_5d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftNonvanishingOnStringOfDefiniteDownStatement
import Definitions.hex_b0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedThetaCorrespondenceAllGoodPrimesStatement
import Definitions.hex_37.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaLiftEigenformIsEigenformStatement
import Definitions.hex_ff.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGenerationFinitePlacesStatement
import Definitions.hex_fb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGenerationAtRealPlacesStatement
import Definitions.hex_f5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaLiftPreservesGoodStatement
import Definitions.hex_af.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTypesExcludeLevelCharacterStatement
import Definitions.hex_89.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasStringOfLift
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_07.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeNZOfNonVanGen
import Definitions.hex_73.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SimplePoleOfHecke
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedHoweLiftRows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift GlobalTheory.Core.Rk.Exh
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.LiftOnto

theorem GlobalTheory.Core.Rk.LiftOnto.liftInj_nonVan_typeNZ_of_classicalTheorems : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.DoublingMethod →
    GlobalTheory.Published.RegularisedSiegelWeilFirstTerm → GlobalTheory.Published.UnramifiedDoublingGL →
    GlobalTheory.Published.HeckeLPartialContinuation → GlobalTheory.Hk3.HoweUnram →
    ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type)
      [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
      GlobalTheory.LiftRows.Given R F → R.FullP → GlobalTheory.LiftRows.LiftInj R ∧ ∀ i t, NonVan R i t ∧ TypeNZ R i t := by sorry
