-- Prove2me | Theorems.hex_cb.hex_4b.Thm_ElliottHalberstam_exists_residue_lower_bound
-- name    : ElliottHalberstam.exists_residue_lower_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:02:53.825574+00:00
-- url     : https://prove2.me/theorems/cb4b27f0-4522-513a-862d-5ea442d649b8
-- title:
--   Estermann's inequality for ζ(s)P(s)
-- statement:
--   There is $C > 0$ with the following property. Let $a$ be an arithmetic function with $a(n) \ge 0$, $a(1) = 1$ and $\sum a(n)n^{-s}$ convergent for $\operatorname{Re} s > 1$. Let $P$ be entire with $\sum_n a(n)n^{-s} = \zeta(s)P(s)$ for $\operatorname{Re} s > 1$. Let $\lambda = P(1) \ge 0$ and $B_0 \ge \max(1, \lambda)$ with $|P(s)| \le B_0$ on the circle $|s - 2| = 3/2$. If $7/8 \le \beta < 1$ and $\operatorname{Re}\big(\zeta(\beta)P(\beta)\big) \le 0$, then
--   $$1 - \beta \le C\,B_0^{\,8(1-\beta)}\,\lambda.$$
--
--   _Role:_ the abstract inequality behind both Estermann bounds used for Siegel's theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelApplication.lean#L110-L208

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_residue_lower_bound :
    ∃ C > (0 : ℝ), ∀ (a : ArithmeticFunction ℂ), (∀ n, 0 ≤ a n) → a 1 = 1 →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) →
      ∀ (P : ℂ → ℂ), Differentiable ℂ P →
      (∀ s : ℂ, 1 < s.re → LSeries ↗a s = riemannZeta s * P s) →
      ∀ (lam B0 : ℝ), 0 ≤ lam → P 1 = lam → 1 ≤ B0 → lam ≤ B0 →
      (∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖P s‖ ≤ B0) →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * P β).re ≤ 0 →
      1 - β ≤ C * B0 ^ (8 * (1 - β)) * lam := by sorry
