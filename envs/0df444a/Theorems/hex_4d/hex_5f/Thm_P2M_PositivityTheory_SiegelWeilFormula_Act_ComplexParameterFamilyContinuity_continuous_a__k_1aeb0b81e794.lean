-- Prove2me | Theorems.hex_4d.hex_5f.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__k_1aeb0b81e794
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__k_1aeb0b81e794
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:30:31.463194+00:00
-- url     : https://prove2.me/theorems/4d5f77c6-de1e-54c6-9753-05dd5e46767f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity continuous a  k 1aeb0b81e794: P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity cont
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity continuous a  k 1aeb0b81e794 construction uses the P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity continuous a  k 1aeb0b81e794 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/IsClosedSiegelParabolic.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/IsClosedSiegelParabolic.lean#L24-L33

import Definitions.hex_92.hex_3f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IsClosedDiagonalStabiliser
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_ba.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKunfSec
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_IsClosedSiegelParabolic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__k_1aeb0b81e794 (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) : Continuous d.a := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«ComplexParameterFamilyContinuity».«continuous_a'_k» := P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__k_1aeb0b81e794
