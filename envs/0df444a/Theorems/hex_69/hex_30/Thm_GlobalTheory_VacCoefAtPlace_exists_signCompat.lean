-- Prove2me | Theorems.hex_69.hex_30.Thm_GlobalTheory_VacCoefAtPlace_exists_signCompat
-- name    : GlobalTheory.VacCoefAtPlace.exists_signCompat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:17:40.05375+00:00
-- url     : https://prove2.me/theorems/6930c490-eafb-5936-8488-dce2d4a3101f
-- title:
--   Vac Coef At Place: exists sign Compat
-- statement:
--   The Vac Coef At Place construction uses the exists sign Compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockCoefficientRealPlaceTwoVacua.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockCoefficientRealPlaceTwoVacua.lean#L70-L77

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsMatrixCoefficientsEqFockRepresentatio
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAtOneRealPlaceOverVacuum
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomials
import Definitions.hex_42.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceGroupsActUnitarilyWeaklyOnTheta
import Definitions.hex_89.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplittingHeckeCharExistsArchimedeanExponent
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoGradedIsometry
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData
import Definitions.hex_31.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyFockModelUnitaryDualPair
import Definitions.hex_11.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientRealPlaceTwoVacua
import Theorems.hex_e9.hex_60.Thm_GlobalTheory_FrameExists_exists_signCompat
import Theorems.hex_71.hex_f9.Thm_GlobalTheory_SignCount_exists_signCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacCoefAtPlace
open GlobalTheory.ArchRec GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting

theorem GlobalTheory.VacCoefAtPlace.exists_signCompat {n : ℕ} (ε : Fin n → Bool) : ∃ (p q : ℕ) (e : Ix p q ≃ Fin n), SignCompat ε e := by sorry
