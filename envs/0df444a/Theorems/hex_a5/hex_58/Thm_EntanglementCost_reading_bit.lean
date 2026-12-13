-- Prove2me | Theorems.hex_a5.hex_58.Thm_EntanglementCost_reading_bit
-- name    : EntanglementCost.reading_bit
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T17:34:26.427833+00:00
-- url     : https://prove2.me/theorems/a558c2d8-a125-5d40-9ced-673e7b4423af
-- title:
--   Reading a fair local bit raises entanglement cost in both outcomes
-- statement:
--   For every prime $p$ with $\ln p\ge336$, there are constants $K,H_0$ such that for every $H\ge H_0$ a fair classical bit on Alice’s side labels two states $\omega_0,\omega_1$ of equal entanglement cost. The flagged state $\Omega$ has total dimension at most $2^{KH}$, and
--   $$\min_i E_C(\omega_i)-E_C(\Omega)\ge\frac{2H}{4p}.$$
--   This is the equal-cost alternative with $m=2H$. The Lean definition uses regularized entanglement of formation in bits.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorem 3, p. 3, equation (5), equal-cost alternative.

import Definitions.hex_fc.hex_2c.Def_ECFlags

open EntanglementCost Nonadditivity

theorem EntanglementCost.reading_bit (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p : ℝ)) :
    ∃ K H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ ω : BitState,
      ω.dim ≤ 2^(K*H) ∧ cost ω.left = cost ω.right ∧
      (2 * (H : ℝ))/(4*p) ≤ min (cost ω.left) (cost ω.right) - cost ω.input := by sorry
