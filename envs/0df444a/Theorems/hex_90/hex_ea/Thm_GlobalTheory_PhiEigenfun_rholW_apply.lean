-- Prove2me | Theorems.hex_90.hex_ea.Thm_GlobalTheory_PhiEigenfun_rholW_apply
-- name    : GlobalTheory.PhiEigenfun.rholW_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:14:20.805402+00:00
-- url     : https://prove2.me/theorems/90ead92d-8086-5167-8843-0d1c3c2f4b95
-- title:
--   Phi Eigenfun: rhol W apply
-- statement:
--   The Phi Eigenfun construction uses the rhol W apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L283-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L283-L292

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.PhiEigenfun.rholW_apply {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U) (w : List (Fin n × Fin n))
    (F : holSpace U) {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ z ∈ U, F.1 z = f z) :
    ∀ z ∈ U, ((w.map fun p => der hU (Matrix.single p.1 p.2 1)).prod F).1 z = RholW w f z := by sorry
