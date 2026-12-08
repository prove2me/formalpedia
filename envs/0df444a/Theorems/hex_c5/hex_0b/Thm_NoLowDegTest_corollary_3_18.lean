-- Prove2me | Theorems.hex_c5.hex_0b.Thm_NoLowDegTest_corollary_3_18
-- name    : NoLowDegTest.corollary_3_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:17.125532+00:00
-- url     : https://prove2.me/theorems/c50b4217-2d59-5b54-9259-f7db0531a748
-- title:
--   Corollary 3.18 — for $M=2^{o(m)}$, $2^{-am}$-approximate $t$-designs for $t=\Omega(M)$, every $a<\frac14\log_2q$
-- statement:
--   Fix a prime $q$ and degrees $d(m)\ge1$, and let $M(m)=\binom{\lfloor m/2\rfloor}{\lfloor(d(m)-1)/2\rfloor}$. Suppose $M=2^{o(m)}$, i.e. for every $\kappa>0$, $M(m)\le2^{\kappa m}$ for all large $m$. Then for every $a<\frac14\log_2q$ there is $c>0$ such that for all large $m$ and every $t\le c\,M(m)$, the uniform ensemble of degree-$d(m)$ phase states is a $2^{-am}$-approximate state $t$-design: $D_{\mathrm{tr}}(\rho^t_{\mathrm{RM}_q[m,d(m)]},\rho^t_{\mathrm{Haar}})\le2^{-am}$.
--
--   Differences from the source:
--   - reading: "is a 2^{−am}-approximate state t-design for t = Ω(M)" → ∃ c > 0, for all large m, every t ≤ c·M(m); reason: a t-design is a t′-design for t′ ≤ t (partial trace), so this is the same as the single t = ⌊cM⌋
--   - encoding: M = 2^{o(m)} → ∀ κ > 0, eventually M(m) ≤ 2^{κm}; reason: definition of 2^{o(m)} for a positive sequence
--   - encoding: degree d (a function of m in an asymptotic statement) → d : ℕ → ℕ with d(m) ≥ 1; reason: as in Theorem 3.17
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Corollary 3.18, p. 18

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Corollary 3.18, arXiv:2608.00265v1, p. 18: in the setting of Theorem 3.17 (fixed prime `q`,
degrees `d(m) ≥ 1`, `M(m) = binom(⌊m/2⌋, ⌊(d(m)−1)/2⌋)`), suppose `M = 2^{o(m)}`. Then for any
`a < ¼ log₂ q`, the uniform ensemble of degree-`d` phase states is a `2^{−am}`-approximate state
`t`-design for `t = Ω(M)`: there is `c > 0` such that, for all large `m`, every `t ≤ c·M(m)` works. -/
theorem corollary_3_18 (q : ℕ) [Fact q.Prime] (d : ℕ → ℕ) (hd : ∀ m, 1 ≤ d m)
    (hM : ∀ κ : ℝ, 0 < κ → ∀ᶠ m : ℕ in Filter.atTop, (((m / 2).choose ((d m - 1) / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (κ * m)) :
    ∀ a : ℝ, a < Real.logb 2 q / 4 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ t : ℕ,
      (t : ℝ) ≤ c * (((m / 2).choose ((d m - 1) / 2) : ℕ) : ℝ) →
      traceNorm (rho (RM q m (d m)) t - rhoHaar (Fin m → ZMod q) t) / 2 ≤ (2 : ℝ) ^ (-(a * m)) := by sorry

end NoLowDegTest
