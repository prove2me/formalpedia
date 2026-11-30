-- Prove2me | Theorems.hex_ad.hex_5a.Thm_deriv_tail
-- name    : deriv_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:40.871013+00:00
-- url     : https://prove2.me/theorems/ad5a4af1-098e-5005-ad10-f2e3045b757e
-- title:
--   deriv tail: deriv tail
-- statement:
--   Uniform Fourier tail bound for the derivative `Dψ(ρe^{iθ})(e^{iθ} c)`, `|c| = 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2519-L2561
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2519-L2561

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem deriv_tail (hψ : IsHelmholtzOn k ψ (ball 0 R)) {R2 M : ℝ} (hR2 : R2 < R)
    (hM : ∀ z ∈ closedBall (0 : ℂ) R2, ‖fderiv ℝ ψ z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ M)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 R2) (c : ℂ) (hc : ‖c‖ = 1) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m => ‖cf (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * c)) m‖) ∧
      ∑' m : ℤ, (if N < m.natAbs then
          ‖cf (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * c)) m‖ else 0) ≤
        t * ((R2 + 1) * M) ^ 2 / 2 +
          (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) := by sorry
