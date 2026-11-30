-- Prove2me | Theorems.hex_69.hex_b0.Thm_GlobalTheory_PhiEigenfun_trace_pow_conj
-- name    : GlobalTheory.PhiEigenfun.trace_pow_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:07.657139+00:00
-- url     : https://prove2.me/theorems/69b0b2af-784f-54c8-9133-c4e324ee7568
-- title:
--   Phi Eigenfun: trace pow conj
-- statement:
--   The Phi Eigenfun construction uses the trace pow conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L46-L51

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.PhiEigenfun.trace_pow_conj {A : Type} [Ring A] [Algebra ℂ A] (M : Matrix (Fin n) (Fin n) A)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (h : Q * P = 1) (m : ℕ) :
    ∑ c, ((P.map (algebraMap ℂ A) * M * Q.map (algebraMap ℂ A)) ^ (m + 1)) c c = ∑ c, (M ^ (m + 1)) c c := by sorry
