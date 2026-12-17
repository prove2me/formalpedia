-- Prove2me | Theorems.hex_6a.hex_1d.Thm_CortildKetels2026_gd_step_of_with_eta
-- name    : CortildKetels2026.gd_step_of_with_eta
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:41:32.00006+00:00
-- url     : https://prove2.me/theorems/6a1d0faa-2948-5e63-a6a9-b1e76cf3120d
-- title:
--   Proof of Theorem 3.1: equation (with_eta) at eta = min(gamma, 1/L) gives the one-step factor phi(gamma)
-- statement:
--   Let f be L-smooth and PL, 0 < mu < L, 0 < gamma < 2/L. If equation (with_eta) holds at x for eta = min(gamma, 1/L), then f(x - gamma grad f(x)) - inf f <= phi(gamma)(f(x) - inf f). This is the paper's three-case argument.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Proof of Theorem 3.1 (from eq:with_eta to the three cases)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem gd_step_of_with_eta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ γ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ < 2 / L) (x : E)
    (heta : f (x - min γ (1 / L) • ∇ f x) - (⨅ y, f y)
      ≤ (1 - min γ (1 / L) * μ) * (f x - (⨅ y, f y) - min γ (1 / L) / 2 * ‖∇ f x‖ ^ 2)) :
    f (x - γ • ∇ f x) - (⨅ y, f y) ≤ gdRate L μ γ * (f x - ⨅ y, f y) := by
  sorry

end CortildKetels2026
