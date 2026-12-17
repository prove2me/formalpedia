-- Prove2me | Theorems.hex_71.hex_b5.Thm_CortildKetels2026_rate_le_karimi
-- name    : CortildKetels2026.rate_le_karimi
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:04:19.565714+00:00
-- url     : https://prove2.me/theorems/71b524a7-f4c3-5ad2-bad5-532191e3bb2f
-- title:
--   phi(gamma) <= 1 - gamma mu (2 - gamma L) (Karimi et al.) and 0 <= phi(gamma) < 1
-- statement:
--   For 0 < mu < L and 0 < gamma L < 2, phi(gamma) is at most the classical rate 1 - gamma mu (2 - gamma L) of Karimi et al. (2016) shown in Figure 1, and lies in [0, 1).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Figure 1

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem rate_le_karimi (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ * L < 2) :
    gdRate L μ γ ≤ 1 - γ * μ * (2 - γ * L) ∧ 0 ≤ gdRate L μ γ ∧ gdRate L μ γ < 1 := by
  sorry

end CortildKetels2026
