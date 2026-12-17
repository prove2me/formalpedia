-- Prove2me | Theorems.hex_a3.hex_6c.Thm_CortildKetels2026_table_rates
-- name    : CortildKetels2026.table_rates
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:41:31.113818+00:00
-- url     : https://prove2.me/theorems/a36c0e53-a696-5837-97ca-30fb10cda144
-- title:
--   Table 1: for gamma L <= 1 the factors of Theorem 4.1 are at most those of Garrigos et al. (2023) and Kong et al. (2025)
-- statement:
--   For gamma L <= 1: 1/(1 + gamma mu)^2 <= 1/(1 + gamma mu (2 - gamma L)) and <= 1/(1 + 2 gamma mu) (convex f), and ((1 + gamma L)/(1 + gamma L + gamma mu))^2 <= (1 + gamma L)^2/((1 + gamma L)^2 + gamma mu (2 + gamma L)) (L-smooth f).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Table 1 (tab:comp_PGD)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem table_rates (L μ γ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 < γ) (hγL : γ * L ≤ 1) :
    1 / (1 + γ * μ) ^ 2 ≤ 1 / (1 + γ * μ * (2 - γ * L)) ∧
    1 / (1 + γ * μ) ^ 2 ≤ 1 / (1 + 2 * γ * μ) ∧
    ((1 + γ * L) / (1 + γ * L + γ * μ)) ^ 2
      ≤ (1 + γ * L) ^ 2 / ((1 + γ * L) ^ 2 + γ * μ * (2 + γ * L)) := by
  sorry

end CortildKetels2026
