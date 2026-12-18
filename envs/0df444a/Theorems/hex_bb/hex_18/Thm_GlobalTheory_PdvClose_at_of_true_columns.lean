-- Prove2me | Theorems.hex_bb.hex_18.Thm_GlobalTheory_PdvClose_at_of_true_columns
-- name    : GlobalTheory.PdvClose.at_of_true_columns
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:18:48.30254+00:00
-- url     : https://prove2.me/theorems/bb181939-4ccc-579e-a699-5acd572a23f8
-- title:
--   Pdv Close: at of true columns
-- statement:
--   The Pdv Close construction uses the at of true columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtOfTrueColumns.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtOfTrueColumns.lean#L30-L47

import Mathlib
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelPairScalarsIsUnitTrueColumnsStatement
import Definitions.hex_ef.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroTrivialStabilisersTrueColumnsStatement
import Definitions.hex_91.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConditionsAtStandardKernelComparisonTrueColumnsStatement
import Definitions.hex_83.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexFormsStatement
import Definitions.hex_73.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfColumnSidePropertiesStatement
import Definitions.hex_57.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleKernelSeriesInertPrimeNonConjugateFrobStatement
import Definitions.hex_7a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusConjugationConditionsAdaptedKernelDatumStatement
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundStandardSeriesInertPlacesStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumEntriesIntegralAwayFromDStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBasesStatement
import Definitions.hex_6a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaCMCurveTheoremsOfAlgebraicTranslaStatement
import Definitions.hex_f2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacobiOfClass
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Definitions.hex_56.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtOfTrueColumns
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PdvClose

theorem GlobalTheory.PdvClose.at_of_true_columns : Formalism.L2.KerInert.AlgTAll → Formalism.L2.KerInert.GenusOneModelExistsLattice → Formalism.L2.KerInert.Rep.CurveDict → Formalism.L2.KerInert.IntInert → ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l), ∀ (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex), GlobalTheory.Pdv.ColNorm I → ColIn.JetsIn I → ex.tw = I.tw l l0 Z → I.StdKer l Z t → GlobalTheory.Pdv.IsEntC t → t.Adapted → t.TopPinned → 3 ≤ B.host.splitBound → 5 ≤ K.dl1 → 4 ≤ K.dl2 → (∀ Ee : OrbitPlaces.Ent (I.rec7 l Z), OrbitPlaces.Shape (I.rec7 l Z) L Gi Ee ∧ ∀ u, ∀ j < B.R.m, ∀ s ∈ B.host.TT, Ee.row u j (false, s) 0 - Ee.row u j (false, s) 1 ≤ 2 * L.sc.a) → GlobalTheory.Pdv.At ex t.ent := by sorry
