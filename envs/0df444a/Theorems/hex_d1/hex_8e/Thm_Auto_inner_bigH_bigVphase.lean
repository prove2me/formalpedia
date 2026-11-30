-- Prove2me | Theorems.hex_d1.hex_8e.Thm_Auto_inner_bigH_bigVphase
-- name    : Auto.inner_bigH_bigVphase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:37:04.81917+00:00
-- url     : https://prove2.me/theorems/d18e1b73-6bc5-5910-8b8a-17c40a2829e8
-- title:
--   Auto: inner big H big Vphase
-- statement:
--   The `x`-integral of `H V(θ)`, expanded.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2212-L2229
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2212-L2229

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.inner_bigH_bigVphase {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    (∫ x, bigH f x * bigVphase f θ x ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            ∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).im := by sorry
