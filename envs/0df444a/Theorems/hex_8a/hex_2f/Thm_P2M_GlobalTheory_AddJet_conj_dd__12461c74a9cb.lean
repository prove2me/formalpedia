-- Prove2me | Theorems.hex_8a.hex_2f.Thm_P2M_GlobalTheory_AddJet_conj_dd__12461c74a9cb
-- name    : P2M_GlobalTheory_AddJet_conj_dd__12461c74a9cb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:16.432475+00:00
-- url     : https://prove2.me/theorems/8a2f5ebb-21bf-5374-93a6-ece7e8e37fe1
-- title:
--   P2 M Global Theory Add Jet conj dd  12461c74a9cb: P2 M Global Theory Add Jet conj dd  12461c74a9cb
-- statement:
--   The P2 M Global Theory Add Jet conj dd  12461c74a9cb construction uses the P2 M Global Theory Add Jet conj dd  12461c74a9cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AddCoordExponentIntegralJetsUnramified.lean#L225-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AddCoordExponentIntegralJetsUnramified.lean#L225-L255

import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_b1.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExponentialSpecification
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_2a.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstZeroOfConstantCoeff
import Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.AddJet
open MvPowerSeries Formalism.L2.KerInert.Jet
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_AddJet_conj_dd__12461c74a9cb (be : MvPowerSeries (Fin 2) K) (a' b' : K) :
    constantCoeff (pderiv K 0 (pderiv K 1 (subst ![C a' * X 0, X 1] be - subst ![X 0, C b' * X 1] be :
      MvPowerSeries (Fin 2) K))) =
      constantCoeff (pderiv K 0 (pderiv K 1 be)) * (a' - b') := by sorry

alias «GlobalTheory».«AddJet».«conj_dd'» := P2M_GlobalTheory_AddJet_conj_dd__12461c74a9cb
