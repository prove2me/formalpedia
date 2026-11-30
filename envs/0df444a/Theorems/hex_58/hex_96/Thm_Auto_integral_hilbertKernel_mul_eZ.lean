-- Prove2me | Theorems.hex_58.hex_96.Thm_Auto_integral_hilbertKernel_mul_eZ
-- name    : Auto.integral_hilbertKernel_mul_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:18:56.629177+00:00
-- url     : https://prove2.me/theorems/589678cf-bc02-5a2d-b2ac-eeeee5b1aead
-- title:
--   Auto: integral hilbert Kernel mul e Z
-- statement:
--   **Lemma 2.1**, identity (2.3): for every integer `n` with `|n| < N`,
--   `∫₀¹ K(θ) e(nθ) dθ = -i sgn(n)`, where `sgn 0 = 0`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L132-L190
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L132-L190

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

theorem Auto.integral_hilbertKernel_mul_eZ (N : ℕ) (n : ℤ) (hn : n.natAbs < N) :
    (∫ θ in (0:ℝ)..1, (hilbertKernel N θ : ℂ) * eZ n θ) = -I * (n.sign : ℂ) := by sorry
