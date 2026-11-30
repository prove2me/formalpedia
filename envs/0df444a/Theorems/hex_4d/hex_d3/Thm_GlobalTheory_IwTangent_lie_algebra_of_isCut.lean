-- Prove2me | Theorems.hex_4d.hex_d3.Thm_GlobalTheory_IwTangent_lie_algebra_of_isCut
-- name    : GlobalTheory.IwTangent.lie_algebra_of_isCut
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:45.596383+00:00
-- url     : https://prove2.me/theorems/4dd398ad-fc6d-59b8-844d-4bc7d4815920
-- title:
--   Iw Tangent: lie algebra of is Cut
-- statement:
--   The Iw Tangent construction uses the lie algebra of is Cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L46-L65

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_IwConst_IsCut_inG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwTangent
variable {n : ℕ}
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.IwTangent.lie_algebra_of_isCut : ∀ (n : ℕ) (ε : Fin n → Bool) (S : Set (Formalism.REAL.UJ ε)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), IsCut ε S E → (∀ X ∈ Submodule.span ℝ (Set.range E), ∀ t : ℝ, ∃ g ∈ S, uMat g = NormedSpace.exp ((t : ℂ) • X)) ∧ (∀ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), (∀ g ∈ S, uMat g - 1 ∈ T) → ∀ i, E i ∈ T) ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, Formalism.REAL.inG ε X → (∀ (t : ℝ) (g : Formalism.REAL.UJ ε), uMat g = NormedSpace.exp ((t : ℂ) • X) → g ∈ S) → X ∈ Submodule.span ℝ (Set.range E) := by sorry
