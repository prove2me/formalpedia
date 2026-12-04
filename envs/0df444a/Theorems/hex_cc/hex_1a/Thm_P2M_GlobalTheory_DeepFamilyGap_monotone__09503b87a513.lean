-- Prove2me | Theorems.hex_cc.hex_1a.Thm_P2M_GlobalTheory_DeepFamilyGap_monotone__09503b87a513
-- name    : P2M_GlobalTheory_DeepFamilyGap_monotone__09503b87a513
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:30.318275+00:00
-- url     : https://prove2.me/theorems/cc1a9909-d949-5186-8220-8661be74dfe8
-- title:
--   P2 M Global Theory Deep Family Gap monotone  09503b87a513: P2 M Global Theory Deep Family Gap monotone  09503b87a513
-- statement:
--   The P2 M Global Theory Deep Family Gap monotone  09503b87a513 construction uses the P2 M Global Theory Deep Family Gap monotone  09503b87a513 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointBoundCuspidalIsometricIntertwinerFamily.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointBoundCuspidalIsometricIntertwinerFamily.lean#L63-L66

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionExponents
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentOrbitCover
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepBound
import Definitions.hex_c9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesStepBoundOfCountingHypothesesStatement
import Definitions.hex_07.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamily
import Theorems.hex_1a.hex_9c.Thm_P2M_GlobalTheory_SobolevBound_monotone__44fc5fd11ff9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DeepFamilyGap

theorem P2M_GlobalTheory_DeepFamilyGap_monotone__09503b87a513 (n : ℕ) (b : ℝ) {P Q : ℕ} (h : P ≤ Q) : beP n b P ≤ beP n b Q := by sorry

alias «GlobalTheory».«DeepFamilyGap».«monotone₂» := P2M_GlobalTheory_DeepFamilyGap_monotone__09503b87a513
