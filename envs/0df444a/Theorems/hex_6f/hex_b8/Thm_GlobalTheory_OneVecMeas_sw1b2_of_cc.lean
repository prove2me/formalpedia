-- Prove2me | Theorems.hex_6f.hex_b8.Thm_GlobalTheory_OneVecMeas_sw1b2_of_cc
-- name    : GlobalTheory.OneVecMeas.sw1b2_of_cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:27:16.761874+00:00
-- url     : https://prove2.me/theorems/6fb871fb-aa43-59cb-bdd0-899fc5beb209
-- title:
--   One Vec Meas: sw1b2 of cc
-- statement:
--   The One Vec Meas construction uses the sw1b2 of cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelOneVectorMeasurableOfCompactSupport.lean#L23-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelOneVectorMeasurableOfCompactSupport.lean#L23-L231

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContDensityOnEqFibreIntegralStatement
import Definitions.hex_16.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresLocalHermitianFormStatement
import Definitions.hex_bf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianOrbitSumFixedLengthLtTopStatement
import Definitions.hex_26.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfLintegralSmoothEqStatement
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdelesStatement
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_92.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTR
import Definitions.hex_87.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompactStatement
import Definitions.hex_a3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousHasCompactSupportInfFinProductTestFuncStatement
import Definitions.hex_1b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultipliableOfRealReOfComplexStatement
import Definitions.hex_e6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanLEqOfRealMeanCReStatement
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.GaugeEx
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.OneVecMeas

theorem GlobalTheory.OneVecMeas.sw1b2_of_cc : GlobalTheory.GaussMean.OneVectorCc → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → SW1b2 F E σ M J := by sorry
