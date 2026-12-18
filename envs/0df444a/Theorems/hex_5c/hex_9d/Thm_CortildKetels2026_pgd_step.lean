-- Prove2me | Theorems.hex_5c.hex_9d.Thm_CortildKetels2026_pgd_step
-- name    : CortildKetels2026.pgd_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:39:14.484363+00:00
-- url     : https://prove2.me/theorems/5c9d8611-6f33-54ce-ae1c-a91cb959a72b
-- title:
--   Theorem 4.1, one step: proximal-gradient descent contracts F - inf F by ((1 + gamma m)/(1 + gamma m + gamma mu))^2
-- statement:
--   Let f be L-smooth and m-weakly convex with -L <= m <= L, h proper, lsc and convex, and F = f + h satisfy the subgradient PL inequality with mu > 0. For 0 < gamma <= 1/L, x in dom h and x+ = prox_(gamma h)(x - gamma grad f(x)): F(x+) - inf F <= ((1 + gamma m)/(1 + gamma m + gamma mu))^2 (F(x) - inf F).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Theorem 4.1 (one step)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem pgd_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (h : E → EReal) (L m μ γ : ℝ) (hL : 0 < L) (hf : LSmooth L f)
    (hm : -L ≤ m ∧ m ≤ L) (hwc : WeaklyConvex m f)
    (hprop : ProperExt h) (hlsc : LowerSemicontinuous h) (hconv : ConvexExt h) (hμ : 0 < μ)
    (Finf : ℝ) (hFinf : IsGLB (Set.range fun z => (f z : EReal) + h z) (Finf : EReal))
    (hPL : ∀ z, h z ≠ ⊤ → ∀ g ∈ subdiff h z,
      (f z : EReal) + h z - Finf ≤ ((‖∇ f z + g‖ ^ 2 / (2 * μ) : ℝ) : EReal))
    (hγ : 0 < γ) (hγL : γ ≤ 1 / L) (x xp : E) (hx : h x ≠ ⊤)
    (hxp : IsProx h γ (x - γ • ∇ f x) xp) :
    (f xp : EReal) + h xp - Finf
      ≤ ((((1 + γ * m) / (1 + γ * m + γ * μ)) ^ 2 : ℝ) : EReal) * ((f x : EReal) + h x - Finf) := by
  sorry

end CortildKetels2026
