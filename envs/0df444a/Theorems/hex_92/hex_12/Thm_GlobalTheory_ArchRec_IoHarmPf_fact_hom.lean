-- Prove2me | Theorems.hex_92.hex_12.Thm_GlobalTheory_ArchRec_IoHarmPf_fact_hom
-- name    : GlobalTheory.ArchRec.IoHarmPf.fact_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:59.603914+00:00
-- url     : https://prove2.me/theorems/921210a3-d70e-52f2-8caf-e01527a45d9d
-- title:
--   Io Harm Pf: fact hom
-- statement:
--   The Io Harm Pf construction uses the fact hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFockMapHarmonicOfDiscreteSeries.lean#L73-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFockMapHarmonicOfDiscreteSeries.lean#L73-L84

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_1f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTraceStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilMaximalCompactFockSubstitutionCharacterStatement
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinors
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_9c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothModelsOnThetaTargets
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuum
import Definitions.hex_cb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeCoefficientWeightEqMinorWeights
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_db.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeValuesKilledByLoweringPart
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_30.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtEqInfMat
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapHarmonicOfDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.IoHarmPf
open GlobalTheory.Mem.RealTranslate GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom
open scoped ComplexOrder
open Formalism.MainNotions.StandardLattice (infMat)
variable {σ : Type*}

theorem GlobalTheory.ArchRec.IoHarmPf.fact_hom {D : D7} {m n : ℕ} (ε : D.what₂.Tau → Fin m → Bool) (x₁ x₂ x₃ : D.what₂.Tau → ℤ)
    (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (e : ℕ) (Q : PolF D m n)
    (hQ : Q.IsHomogeneous e) : (GlobalTheory.JointHarm.fact ε x₁ x₂ x₃ k u Q).IsHomogeneous e := by sorry
