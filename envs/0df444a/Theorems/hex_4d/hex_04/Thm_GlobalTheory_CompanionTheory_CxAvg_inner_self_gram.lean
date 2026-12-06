-- Prove2me | Theorems.hex_4d.hex_04.Thm_GlobalTheory_CompanionTheory_CxAvg_inner_self_gram
-- name    : GlobalTheory.CompanionTheory.CxAvg.inner_self_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:01.221554+00:00
-- url     : https://prove2.me/theorems/4d042fcc-a1a4-5b43-b8fb-f308e3df5dc9
-- title:
--   Cx Avg: inner self gram
-- statement:
--   The Cx Avg construction uses the inner self gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnitary.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnitary.lean#L46-L50

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxAvg
variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  (μ : Measure K) [μ.IsHaarMeasure] (F : K →* (E →L[ℂ] E))
local notation "adj" => ContinuousLinearMap.adjoint
variable {F}

theorem GlobalTheory.CompanionTheory.CxAvg.inner_self_gram (hF : Continuous F) (v : E) :
    ⟪v, gram μ F v⟫_ℂ = ((∫ k, ‖F k v‖ ^ 2 ∂μ : ℝ) : ℂ) := by sorry
