-- Prove2me | Theorems.hex_9e.hex_53.Thm_GlobalTheory_RowsFinMult_finiteDimensional_of_bound
-- name    : GlobalTheory.RowsFinMult.finiteDimensional_of_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:23:04.466099+00:00
-- url     : https://prove2.me/theorems/9e539f3d-b9cc-5bc3-8abf-309ad154fcd3
-- title:
--   Rows Fin Mult: finite Dimensional of bound
-- statement:
--   The Rows Fin Mult construction uses the finite Dimensional of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalRowsSpaceDiscreteSeriesCount.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalRowsSpaceDiscreteSeriesCount.lean#L29-L49

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_bc.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocDecOfDecGap
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativeProperties
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdempotentIntertwinerImagesCuspidalOfLevelStatement
import Definitions.hex_6d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBoundStatement
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamilyStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepresentativeBoundedEvaluation
import Definitions.hex_31.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfLe
import Definitions.hex_35.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRowRepresentativesLowestKTypeStatement
import Definitions.hex_37.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneCountingHypotheses
import Definitions.hex_d5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqFundamentalDomainInter
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RowsFinMult

theorem GlobalTheory.RowsFinMult.finiteDimensional_of_bound {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) (N : ℕ)
    (h : ∀ S : Submodule ℂ V, S ≤ W → FiniteDimensional ℂ S → Module.finrank ℂ S ≤ N) :
    FiniteDimensional ℂ W := by sorry
