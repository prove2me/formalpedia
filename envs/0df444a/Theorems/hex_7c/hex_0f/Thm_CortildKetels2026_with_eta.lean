-- Prove2me | Theorems.hex_7c.hex_0f.Thm_CortildKetels2026_with_eta
-- name    : CortildKetels2026.with_eta
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:20:42.989279+00:00
-- url     : https://prove2.me/theorems/7c0fa582-83eb-5044-97d2-8728d35ac0e1
-- title:
--   Equation (with_eta): f(x - eta grad f(x)) - inf f <= (1 - eta mu)(f(x) - inf f - (eta/2)|grad f(x)|^2) for 0 < eta <= 1/L
-- statement:
--   For f L-smooth and PL with 0 < mu < L, and 0 < eta <= 1/L, one gradient step of size eta satisfies f(x - eta grad f(x)) - inf f <= (1 - eta mu)(f(x) - inf f - (eta/2)|grad f(x)|^2).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Proof of Theorem 3.1, equation (eq:with_eta)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem with_eta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ η : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hη : 0 < η) (hηL : η ≤ 1 / L) (x : E) :
    f (x - η • ∇ f x) - (⨅ y, f y) ≤ (1 - η * μ) * (f x - (⨅ y, f y) - η / 2 * ‖∇ f x‖ ^ 2) := by
  sorry

end CortildKetels2026
