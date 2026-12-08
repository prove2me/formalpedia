-- Prove2me | Theorems.hex_7b.hex_ab.Thm_StabPolytopeMagic_eq_D9_D10
-- name    : StabPolytopeMagic.eq_D9_D10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:24.022389+00:00
-- url     : https://prove2.me/theorems/7babc3f1-5a3d-501c-b164-e2bf8e679cc6
-- title:
--   Eqs. (D9)-(D10) (proof of Theorem 4) — exponential tails $Ce^{-c_\varepsilon d}$ on both sides of $k=2d/\pi$
-- statement:
--   There is a universal constant $C>0$ such that for every fixed $0<\varepsilon<1$ there is $c_\varepsilon>0$ (depending only on $\varepsilon$) with, for all sufficiently large $d=2^n$ and every $k\ge1$, $\rho\sim\pi_{d,k}$:
--   $$\Pr[\mathcal D(\rho)\le1]\le Ce^{-c_\varepsilon d}\ \text{ if } k\le(1-\varepsilon)\tfrac{2d}{\pi}\quad(D9),\qquad \Pr[\mathcal D(\rho)>1]\le Ce^{-c_\varepsilon d}\ \text{ if } k\ge(1+\varepsilon)\tfrac{2d}{\pi}\quad(D10).$$
--
--   Differences from the source:
--   - reading: "for all sufficiently large d", "C > 0 universal", "c_ε depends only on ε" → C chosen before ε; for each ε a c_ε > 0 and a threshold n₀, with both bounds for every n ≥ n₀ and every k ≥ 1; reason: C comes from Lévy's lemma (D6) and is universal; a_ε and the largeness of d in (D8) depend on ε only; (D8) holds uniformly for k ≥ 1
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eqs. (D9)-(D10) (proof of Theorem 4), p. 10

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eqs. (D9)-(D10) (proof of Theorem 4), arXiv:2609.03944v3, p. 10. There is a universal `C > 0`
such that for every fixed `0 < ε < 1` there is `c_ε > 0` (depending only on `ε`) with, for all
sufficiently large `d = 2^n` and every `k ≥ 1`: `Pr[D(ρ) ≤ 1] ≤ C e^{−c_ε d}` when
`k ≤ (1 − ε) 2d/π` (D9), and `Pr[D(ρ) > 1] ≤ C e^{−c_ε d}` when `k ≥ (1 + ε) 2d/π` (D10). -/
theorem eq_D9_D10 :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ cε : ℝ, 0 < cε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
      1 ≤ k →
      ((k : ℝ) ≤ (1 - ε) * (2 * (2 : ℝ) ^ n / Real.pi) →
        (inducedMeasure (QAlgorithms.Qubits n) k {ρ | paulinorm n ρ ≤ 1}).toReal ≤
          C * Real.exp (-(cε * (2 : ℝ) ^ n))) ∧
      ((1 + ε) * (2 * (2 : ℝ) ^ n / Real.pi) ≤ (k : ℝ) →
        (inducedMeasure (QAlgorithms.Qubits n) k {ρ | 1 < paulinorm n ρ}).toReal ≤
          C * Real.exp (-(cε * (2 : ℝ) ^ n))) := by sorry

end StabPolytopeMagic
