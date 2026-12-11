-- Prove2me | Theorems.hex_76.hex_70.Thm_GlobalTheory_PsCo_Plug_ellTrace_of_middleX
-- name    : GlobalTheory.PsCo.Plug.ellTrace_of_middleX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:10:56.904194+00:00
-- url     : https://prove2.me/theorems/767066e5-272e-59a0-b707-01d00c3957bd
-- title:
--   Plug: ell Trace of middle X
-- statement:
--   The Plug construction uses the ell Trace of middle X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllTraceOfMiddleX.lean#L92-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllTraceOfMiddleX.lean#L92-L173

import Mathlib
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
import Definitions.hex_ef.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_HasDSComp
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
import Definitions.hex_3c.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_CompSt
import Definitions.hex_54.hex_e1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_CptSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_fd.hex_37.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_UnitarySiegelSets_SiegelSetUnitaryHolds
import Definitions.hex_2f.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_RegClassIntHolds
import Definitions.hex_10.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllTraceOfMiddleX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestDataX PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPartX TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Plug
open GlobalTheory.CompanionTheory.EllTrace
open GlobalTheory.TruncKer

theorem GlobalTheory.PsCo.Plug.ellTrace_of_middleX : MainStatements.RegularCuspidalTrace.RegClassInt → MainStatements.RegularCuspidalTrace.RegClassFin → (∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed.CuspidalOperators V μ) → GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing.ParabolicAndConstTermX → GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup.IwahoriEigenvalues → GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple → GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.NonFieldTypeVanishingX → HyperZeroX → EllTraceX := by sorry
