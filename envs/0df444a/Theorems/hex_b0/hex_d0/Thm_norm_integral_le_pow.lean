-- Prove2me | Theorems.hex_b0.hex_d0.Thm_norm_integral_le_pow
-- name    : norm_integral_le_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:52:24.870126+00:00
-- url     : https://prove2.me/theorems/b0d0ecb0-6881-5b30-b399-7ab97f0f5ef5
-- title:
--   norm integral le pow: norm integral le pow
-- statement:
--   `‖∫₀ᵗ f‖ ≤ K |t|ⁿ⁺¹ / (n+1)` when `‖f s‖ ≤ K |s|ⁿ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L456-L483
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L456-L483

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem norm_integral_le_pow {f : ℝ → 𝔸} {K : ℝ} {n : ℕ}
    (hb : ∀ s, ‖f s‖ ≤ K * |s| ^ n) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ K * |t| ^ (n + 1) / (n + 1) := by sorry
