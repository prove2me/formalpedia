-- Prove2me | Theorems.hex_af.hex_4e.Thm_BosonAntiConc_corollary_1_E
-- name    : BosonAntiConc.corollary_1_E
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:11.088906+00:00
-- url     : https://prove2.me/theorems/af4ee5c8-ec14-576f-a233-f594ea8518f2
-- title:
--   Corollary 1 (Appendix E) — anti-concentration of boson sampling for $1\le\beta<2$ (corrected: $0\le\alpha\le1$, integer $m(n)$)
-- statement:
--   Fix constants $c\ge1$ and $1\le\beta<2$, let $m=m(n)$ satisfy $m(n)\ge n$ and $|m(n)-cn^\beta|\le1$ for all large $n$, and let $0\le\alpha\le1$. Then the output distribution of a boson sampler fed with the collision-free input is anti-concentrated in the asymptotic limit:
--   $$\Pr_{\substack{U\sim U(m)\\ S\sim\Phi_m^n}}\Big[p_U(S)\ge\frac{\alpha}{|\Phi_m^n|}\Big]\ \ge\ (1-\alpha)^2\,\frac{1}{1+m/n}$$
--   up to a factor $1-\varepsilon$: for every $\varepsilon>0$ the inequality with right-hand side $(1-\varepsilon)(1-\alpha)^2/(1+m/n)$ holds for all large $n$. Equivalently, $\liminf_{n\to\infty}(1+m/n)\Pr[\,\cdot\,]\ge(1-\alpha)^2$. Here $U$ is Haar-random and $S$ is uniform on $\Phi_m^n$, independently.
--
--   This extends anti-concentration of boson sampling from the dilute regime $m=\Omega(n^2)$ to every polynomial regime $m=cn^\beta$ with $1\le\beta<2$, including the linear regime.
--
--   **Formalization Note** The probability is $|\Phi_m^n|^{-1}\sum_S\mathrm{Haar}\{U:p_U(S)\ge\alpha/|\Phi_m^n|\}$.
--
--   Differences from the source:
--   - reading: 'anti-concentrated in the asymptotic limit, i.e. Pr[…] ≥ (1−α)²/(1+m/n)' → for every ε > 0, eventually Pr[…] ≥ (1−ε)(1−α)²/(1+m/n); reason: the literal inequality for every n is not what the proof gives (Pr ≥ (1−α)²/P_2 with P_2 > 1 + m/n in general); the asymptotic ratio form is the content of 'in the asymptotic limit'
--   - correction: α unquantified → 0 ≤ α ≤ 1; reason: Paley–Zygmund (Eqs. (27), (E129)) needs 0 ≤ α ≤ 1 and the claim fails outside it (α = 3 would force a probability ≥ 2; α = −1, β = c = 1 would force Pr ≥ 4/(1+m/n) → 2); the endpoints α = 0, 1 are kept
--   - correction: m = c n^β (an integer only for special c, β) → any m(n) ∈ ℕ with |m(n) − c n^β| ≤ 1 and m(n) ≥ n for all large n; reason: integrality: m must be a natural number; the conclusion is insensitive to O(1) changes of m
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section E 3, Corollary 1, p. 55 (Eqs. (E128)–(E129))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Corollary 1 (Appendix E)** (anti-concentration beyond the dilute regime; arXiv:2604.14323v1,
Corollary 1, p. 55). Fix `c ≥ 1`, `1 ≤ β < 2`, a sequence `m(n) ∈ ℕ` with `|m(n) − c n^β| ≤ 1` and
`m(n) ≥ n` for all large `n`, and `α ∈ [0, 1]`. In the asymptotic limit the boson-sampling output
distribution is anti-concentrated:
`Pr_{U∼U(m), S∼Φ_m^n}[p_U(S) ≥ α/|Φ_m^n|] ≥ (1 − α)² / (1 + m/n)` up to a factor `1 − ε`, for every
`ε > 0` and all large `n` (equivalently `liminf (1 + m/n) Pr[…] ≥ (1 − α)²`). -/
theorem corollary_1_E (c β : ℝ) (hc : 1 ≤ c) (hβ1 : 1 ≤ β) (hβ2 : β < 2) (m : ℕ → ℕ)
    (hmn : ∀ᶠ n in atTop, |(m n : ℝ) - c * (n : ℝ) ^ β| ≤ 1 ∧ n ≤ m n)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (1 - ε) * (1 - α) ^ 2 / (1 + (m n : ℝ) / n) ≤ antiConcProb (m n) n α := by sorry

end BosonAntiConc
