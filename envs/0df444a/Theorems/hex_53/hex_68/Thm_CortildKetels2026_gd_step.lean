-- Prove2me | Theorems.hex_53.hex_68.Thm_CortildKetels2026_gd_step
-- name    : CortildKetels2026.gd_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:43:37.694684+00:00
-- url     : https://prove2.me/theorems/5368017e-be53-5e8a-8cb5-828de561ebf6
-- title:
--   Theorem 3.1, one step: f(x - gamma grad f(x)) - inf f <= phi(gamma)(f(x) - inf f) for 0 < gamma < 2/L
-- statement:
--   For f L-smooth and PL with 0 < mu < L and 0 < gamma < 2/L, one gradient step contracts the objective gap by at least the factor phi(gamma).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Theorem 3.1 (one step)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem gd_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ γ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ < 2 / L) (x : E) :
    f (x - γ • ∇ f x) - (⨅ y, f y) ≤ gdRate L μ γ * (f x - ⨅ y, f y) := by
  sorry

end CortildKetels2026
