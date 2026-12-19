-- Prove2me | Theorems.hex_69.hex_d4.Thm_GlobalTheory_LiftsOnly_levW_of_span
-- name    : GlobalTheory.LiftsOnly.levW_of_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:31:29.476325+00:00
-- url     : https://prove2.me/theorems/69d40d3d-2d39-5ed3-a47d-7ddaef59b8e2
-- title:
--   Lifts Only: lev W of span
-- statement:
--   The Lifts Only construction uses the lev W of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowPartNeBotPositiveDimension.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowPartNeBotPositiveDimension.lean#L117-L126

import Mathlib
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_7f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowEigensystemCarriedByFiniteType
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPartnerCombinationGoodInertLift
import Definitions.hex_6e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelWFormsEqPrincipalForms
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelWOrthogonalSumOfParts
import Definitions.hex_41.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeClose
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertJunkColIn3
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRowPartNeBotPositiveDimension
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosAtBase
import Definitions.hex_21.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTypeCarriesOnePart
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryRep
import Definitions.hex_27.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPart
import Definitions.hex_b2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodFormsDefiniteExist
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_86.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftScalarIdentityMatchingAdjointInjectiveStatement
import Definitions.hex_1c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialLFunctionFromPrintResultsStatement
import Definitions.hex_6a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesLiftDataStatement
import Definitions.hex_bd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesUnitEquivStatement
import Definitions.hex_ab.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibilityStatement
import Definitions.hex_50.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormNormEqAtConjugateEmbedding
import Definitions.hex_5d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowPartNeBotPositiveDimension
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn GlobalTheory.LiftRows
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.LiftsOnly
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.LiftsOnly.levW_of_span (hCusp : GlobalTheory.Published.CuspRapidDecay) (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ}
    (hOk : A3.fam3.Ok3 s) (hC : R.WeakCharacterisation F) (hEx : R.toRealDat.ExAt) (hGS : GoodStable A3.A.X) (hCD : GlobalTheory.CuspMult.CuspDecomp D)
    (hME : GlobalTheory.CuspMult.MultEq R.toRealDat) (hBlock : (R.toCx3 F).zs.InBlock) (hCar : ∀ c, R.EEc c ≠ ⊥ → ∃ p, R.Carries p c)
    (hScal : 0 < R.kap ∧ ∀ i t p, 0 < R.lam3 i t p A3.A.v0) (hA : R.PThmA) (hLT : Formalism.IndefR.Rat.LiftTest (R.toCx3 F))
    (hU : R.toRealDat.LUnif) : R.PLevW F := by sorry
