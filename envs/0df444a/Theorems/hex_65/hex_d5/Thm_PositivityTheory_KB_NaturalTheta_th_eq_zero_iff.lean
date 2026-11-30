-- Prove2me | Theorems.hex_65.hex_d5.Thm_PositivityTheory_KB_NaturalTheta_th_eq_zero_iff
-- name    : PositivityTheory.KB.NaturalTheta.th_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:01.108416+00:00
-- url     : https://prove2.me/theorems/65d59455-40a9-57c3-8be6-0dc663b5662e
-- title:
--   Natural Theta: th eq zero iff
-- statement:
--   The Natural Theta construction uses the th eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ThEqZeroIff.lean#L89-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ThEqZeroIff.lean#L89-L131

import Mathlib
import Definitions.hex_66.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ThEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable {C2 C1 C0 H V2 V1 V0 : Type} [AddCommGroup C2] [AddCommGroup C1] [AddCommGroup C0]
  [AddCommGroup H] [Module ℤ H]
  [AddCommGroup V2] [AddCommGroup V1] [AddCommGroup V0]
  [Module ℝ V2] [Module ℝ V1] [Module ℝ V0]
  (d1 : C2 →ₗ[ℤ] C1) (d0 : C1 →ₗ[ℤ] C0) (p : LinearMap.ker d0 →ₗ[ℤ] H)
  (e2 : ℝ ⊗[ℤ] C2 ≃ₗ[ℝ] V2) (e1 : ℝ ⊗[ℤ] C1 ≃ₗ[ℝ] V1) (e0 : ℝ ⊗[ℤ] C0 ≃ₗ[ℝ] V0)
  (D1 : V2 →ₗ[ℝ] V1) (D0 : V1 →ₗ[ℝ] V0)

theorem PositivityTheory.KB.NaturalTheta.th_eq_zero_iff (hdd : d0 ∘ₗ d1 = 0) (hker : ∀ x, p x = 0 ↔ x.1 ∈ LinearMap.range d1)
    (hp : Function.Surjective p)
    (h1 : D1 ∘ₗ e2.toLinearMap = e1.toLinearMap ∘ₗ d1.baseChange ℝ)
    (h0 : D0 ∘ₗ e1.toLinearMap = e0.toLinearMap ∘ₗ d0.baseChange ℝ) (z : LinearMap.ker D0) :
    th d0 p e1 e0 D0 h0 z = 0 ↔ z.1 ∈ LinearMap.range D1 := by sorry
