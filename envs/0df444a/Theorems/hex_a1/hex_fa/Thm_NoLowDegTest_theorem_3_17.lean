-- Prove2me | Theorems.hex_a1.hex_fa.Thm_NoLowDegTest_theorem_3_17
-- name    : NoLowDegTest.theorem_3_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:24.439581+00:00
-- url     : https://prove2.me/theorems/a1faaf11-4c03-5fbb-ab84-84c94c95f4f0
-- title:
--   Theorem 3.17 — uniform degree-$d$ phase states are $\gamma$-approximate $t$-designs for $t\le c\min\{M,\gamma^2q^{m/2}\}$
-- statement:
--   There is a universal constant $c>0$ such that the following holds. Let $q$ be prime, $m\in\mathbb N$, $d\ge1$, $C=\mathrm{RM}_q[m,d]$, $d_0=\lfloor(d-1)/2\rfloor$, $M=\binom{\lfloor m/2\rfloor}{d_0}$ and $\gamma_\star=\sqrt{M/q^{m/2}}$. For every $\gamma\in(0,1)$, the uniform ensemble of degree-$d$ phase states is a $\gamma$-approximate state $t$-design in trace distance, $D_{\mathrm{tr}}(\rho^t_C,\rho^t_{\mathrm{Haar}})\le\gamma$, for every $t\le cM$ if $\gamma\ge\gamma_\star$ and for every $t\le c\gamma^2q^{m/2}$ if $\gamma<\gamma_\star$.
--
--   Differences from the source:
--   - reading: case condition printed "γ ≥ γ⋆∗" → γ ≥ γ⋆; reason: the stray ∗ is a typo; the proof says "M = γ²q^{m/2} occurs at γ = γ⋆", which fixes the case split at γ⋆
--   - reading: "t ≤ c · {…}, where c > 0 is a universal constant" → ∃ c > 0 before ∀ q, m, d, γ, t; reason: universal = independent of q, m, d, γ and t
--   - encoding: d unrestricted → d ≥ 1; reason: at d = 0, M = binom(⌊m/2⌋, −1) is undefined/0 and the bound reads t ≤ 0
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 3.17, p. 17

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Theorem 3.17, arXiv:2608.00265v1, p. 17: let `q` be prime, `C = RM_q[m,d]`, `d₀ = ⌊(d−1)/2⌋`,
`M = binom(⌊m/2⌋, d₀)` and `γ⋆ = √(M/q^{m/2})`. For every `γ ∈ (0,1)` the uniform ensemble of degree-`d`
phase states is a `γ`-approximate state `t`-design in trace distance for `t ≤ c·M` if `γ ≥ γ⋆` and
`t ≤ c·γ²q^{m/2}` if `γ < γ⋆`, where `c > 0` is a universal constant. -/
theorem theorem_3_17 :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [Fact q.Prime] (m d : ℕ), 1 ≤ d → ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∀ t : ℕ,
        (if Real.sqrt ((((m / 2).choose ((d - 1) / 2) : ℕ) : ℝ) / (q : ℝ) ^ ((m : ℝ) / 2)) ≤ γ then
            (t : ℝ) ≤ c * (((m / 2).choose ((d - 1) / 2) : ℕ) : ℝ)
          else (t : ℝ) ≤ c * γ ^ 2 * (q : ℝ) ^ ((m : ℝ) / 2)) →
        traceNorm (rho (RM q m d) t - rhoHaar (Fin m → ZMod q) t) / 2 ≤ γ := by sorry

end NoLowDegTest
