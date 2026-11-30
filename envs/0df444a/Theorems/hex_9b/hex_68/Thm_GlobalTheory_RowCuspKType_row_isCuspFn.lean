-- Prove2me | Theorems.hex_9b.hex_68.Thm_GlobalTheory_RowCuspKType_row_isCuspFn
-- name    : GlobalTheory.RowCuspKType.row_isCuspFn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:20:07.788395+00:00
-- url     : https://prove2.me/theorems/9b683060-23a4-5bd8-b586-e143202e4f3e
-- title:
--   Row Cusp KType: row is Cusp Fn
-- statement:
--   The Row Cusp KType construction uses the row is Cusp Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountedVectorsAreCuspFormsSingleLowestKType.lean#L85-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountedVectorsAreCuspFormsSingleLowestKType.lean#L85-L114

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_ea.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProof
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientIntegrableMajorant
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_21.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfConvolutionFixedModerateGrowthStatement
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentIntegralDiscreteSeriesVanishStatement
import Definitions.hex_9c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepresentativeBoundedEvaluationStatement
import Definitions.hex_e7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountedVectorsAreCuspFormsSingleLowestKType
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RowCuspKType

theorem GlobalTheory.RowCuspKType.row_isCuspFn : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ), IsDSData B d → (∀ v, Formalism.MainNotions.S.IsKTypeOf (B.I.ε v) (B.σ v) (Formalism.QuantumDeterminants.lowK (B.I.ε v) (B.lam v)) (Formalism.MainNotions.S.lowKSub (B.I.ε v) (B.lam v) (B.σ v))) → 1 ≤ B.g → (∀ v, 120 * (B.I.n : ℝ) * ((rkR (B.I.ε v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h) → LocDec B h → HBig B 40 h → ∀ T, B.I.IsRConv B.μf B.fund B.R (phe B d) T → ∀ A ∈ B.I.eHom B.σs B.μf B.fund B.R B.Re, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (A (B.tens B.w))) := by sorry
