-- Prove2me | Theorems.hex_c6.hex_a2.Thm_GlobalTheory_Count_Cartan_cartan_distances
-- name    : GlobalTheory.Count.Cartan.cartan_distances
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:25:27.420658+00:00
-- url     : https://prove2.me/theorems/c6a2a7d3-848f-46c5-8864-5b4304191560
-- title:
--   Cartan: cartan distances
-- statement:
--   The Cartan construction uses the cartan distances property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L377-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L377-L396

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}

theorem GlobalTheory.Count.Cartan.cartan_distances : ∀ (n : ℕ) (ε : Fin n → Bool), (∀ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Kset ε → inP ε X → dHS (k * NormedSpace.exp X) = Real.sqrt (hs X)) ∧ (∀ g g' : UJ ε, 1 ≤ n → 0 ≤ dOp (uMat g) ∧ dOp (uMat g⁻¹) = dOp (uMat g) ∧ dOp (uMat (g * g')) ≤ dOp (uMat g) + dOp (uMat g') ∧ Real.sqrt 2 * dOp (uMat g) ≤ dHS (uMat g) ∧ dHS (uMat g) ≤ Real.sqrt (2 * rkR ε) * dOp (uMat g)) ∧ (∀ k ∈ Kset ε, ∀ k' ∈ Kset ε, ∀ g : UJ ε, dOp (k * uMat g * k') = dOp (uMat g) ∧ dHS (k * uMat g * k') = dHS (uMat g)) ∧ Continuous (fun g : UJ ε => dHS (uMat g)) ∧ Continuous (fun g : UJ ε => dOp (uMat g)) := by sorry
