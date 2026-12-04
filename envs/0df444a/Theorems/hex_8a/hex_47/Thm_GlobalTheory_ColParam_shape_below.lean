-- Prove2me | Theorems.hex_8a.hex_47.Thm_GlobalTheory_ColParam_shape_below
-- name    : GlobalTheory.ColParam.shape_below
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:03:09.247393+00:00
-- url     : https://prove2.me/theorems/8a4744f5-be3e-548c-a13c-3035bdd22e6f
-- title:
--   Col Param: shape below
-- statement:
--   The Col Param construction uses the shape below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowRealParameterSuccAllPlusLowestWeights.lean#L176-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowRealParameterSuccAllPlusLowestWeights.lean#L176-L207

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeights
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColParam
open GlobalTheory.Grid Finset

theorem GlobalTheory.ColParam.shape_below {n T : ℕ} (c : ℝ) (lam : Fin n → ℝ) (hl : StrictAnti lam) (hb : ∀ a, c < lam a)
    (lam' : Fin (n + T) → ℝ) (h' : StrictAnti lam')
    (hr : ∀ x : ℝ, x ∈ Set.range lam' ↔ x ∈ Set.range lam ∨ ∃ d : ℕ, d < T ∧ x = c - d) (b : Fin (n + T)) :
    lam' b = if h : (b : ℕ) < n then lam ⟨b, h⟩ else c - (((b : ℕ) - n : ℕ) : ℝ) := by sorry
