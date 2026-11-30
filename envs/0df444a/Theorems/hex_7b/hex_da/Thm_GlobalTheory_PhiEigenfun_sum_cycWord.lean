-- Prove2me | Theorems.hex_7b.hex_da.Thm_GlobalTheory_PhiEigenfun_sum_cycWord
-- name    : GlobalTheory.PhiEigenfun.sum_cycWord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:14:25.419728+00:00
-- url     : https://prove2.me/theorems/7bda5c8e-3df9-4575-a70c-6e3438d5e5f0
-- title:
--   Phi Eigenfun: sum cyc Word
-- statement:
--   The Phi Eigenfun construction uses the sum cyc Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L104-L117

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

theorem GlobalTheory.PhiEigenfun.sum_cycWord {A : Type} [Ring A] (E : Fin n → Fin n → A) (m : ℕ) :
    ∑ a : Fin (m + 1) → Fin n, ((cycWord a).map fun p => E p.1 p.2).prod = ∑ c, (Matrix.of E ^ (m + 1)) c c := by sorry
