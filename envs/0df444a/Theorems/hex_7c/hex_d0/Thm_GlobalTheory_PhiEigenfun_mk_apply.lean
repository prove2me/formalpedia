-- Prove2me | Theorems.hex_7c.hex_d0.Thm_GlobalTheory_PhiEigenfun_mk_apply
-- name    : GlobalTheory.PhiEigenfun.mk_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:13:08.802044+00:00
-- url     : https://prove2.me/theorems/7cd01018-2d1f-46f6-ba2e-34bf22146c01
-- title:
--   Phi Eigenfun: mk apply
-- statement:
--   The Phi Eigenfun construction uses the mk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L152-L155

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
open GlobalTheory GlobalTheory.PhiEigenfun
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.PhiEigenfun.mk_apply {U : Set E} (hU : IsOpen U) (F : E → ℂ)
    (hF : AnalyticOnNhd ℂ F U) {z : E} (hz : z ∈ U) : (mk hU F hF).1 z = F z := by sorry
