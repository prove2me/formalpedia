-- Prove2me | Theorems.hex_d1.hex_0c.Thm_GlobalTheory_Dec_LowFix_exists_deriv
-- name    : GlobalTheory.Dec.LowFix.exists_deriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:21.576161+00:00
-- url     : https://prove2.me/theorems/d10cef2b-51e0-569e-921a-ef114df35ef2
-- title:
--   Low Fix: exists deriv
-- statement:
--   The Low Fix construction uses the exists deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean#L13-L28

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.LowFix
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.Dec.LowFix.exists_deriv (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W))
    (h : DifferentiableAt ℂ (fun y : Fin n → Fin n → ℂ => τ (Matrix.of y))
      (fun i j => (1 : Matrix (Fin n) (Fin n) ℂ) i j)) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (W →L[ℂ] W), ∀ N v,
      HasDerivAt (fun z : ℂ => τ (1 + z • N) v) (D N v) 0 := by sorry
