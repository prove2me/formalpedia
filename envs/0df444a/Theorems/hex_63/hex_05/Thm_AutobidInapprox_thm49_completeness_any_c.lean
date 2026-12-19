-- Prove2me | Theorems.hex_63.hex_05.Thm_AutobidInapprox_thm49_completeness_any_c
-- name    : AutobidInapprox.thm49_completeness_any_c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:19:27.105141+00:00
-- url     : https://prove2.me/theorems/6305e98a-f158-5c01-8fcf-fc0d1654ce8c
-- title:
--   Theorem 4.9 completeness for every responsiveness constant: $\mathrm{Wel}\ge(1+\varepsilon)|C|+(1-\delta)\#\mathrm{sat}(z)+\dots$
-- statement:
--   This is the completeness (YES-case) half of the welfare gap in Theorem 4.9, for one fixed labeling. Here the responsiveness requirement (Item 3 of Definition 4.7) holds for **every** constant $c > 0$ at once.
--
--   **Setting.** Take a label CSP with $d$ variables, label set $\Sigma$ with $|\Sigma| \ge 2$, and clause set $\mathcal C$, where each clause is a set of variable–label pairs. Consider the Theorem 4.9 reduction instance (Section 4.2, Table 5) with parameters $\eta, K > 0$ and $0 < \varepsilon < 1$, and with a scale $M$ satisfying
--
--   $$
--   1 + \varepsilon \le M(1-\varepsilon).
--   $$
--
--   Let $0 \le \mu < 1$, $\alpha, \beta \ge 0$ and $T \ge 1$, and set
--
--   $$
--   \delta = \frac{\varepsilon M}{M - 1 - \varepsilon} \in (0, 1].
--   $$
--
--   **Statement.** For every labeling $z : [d] \to \Sigma$ there is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence $(m^{(t)}, x^{(t)})_{t\le T}$ on the reduction instance with two properties.
--
--   1. Item 3 holds with every constant $c > 0$.
--   2. Its average welfare satisfies
--   $$
--   \mathrm{Wel} \;\ge\; \eta\, d\,(|\Sigma| M + K) + (1+\varepsilon)\,|\mathcal C| + (1-\delta)\,\#\mathrm{sat}(z),
--   $$
--   where $\#\mathrm{sat}(z)$ is the number of clauses containing a pair $(v, z(v))$.
--
--   **Role.** This removes the restriction $c\,\varepsilon(1-\mu) \le \mu M$ of the [fixed-constant completeness lemma](p2m:theorem/d4c8c8ee-051f-5c7d-bec8-71a15587b3fe). The witness is the same constant sequence, except that the autobidder of a satisfied clause takes the fraction $\delta$ of its incumbent item instead of $\varepsilon$. With this fraction its cumulative value equals its cumulative payment, so its value-to-payment ratio is exactly $1$. The responsiveness hypothesis $r \ge 1 + s$ with $s > 0$ therefore never applies to it. With the paper's choice $M = 1/\varepsilon$ and small $\varepsilon$, $\delta = \varepsilon/(1-\varepsilon-\varepsilon^2) = O(\varepsilon)$, so the YES-case welfare is still $(2 - O(\varepsilon))|\mathcal C|$ when $z$ satisfies every clause.
--
--   **Formalization Note.** The instance is `wcspInstance`, the sequence property is `IsResponsive`, and the second conjunct is Item 3 of `IsResponsive` stated for every constant `c > 0`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (completeness direction), Section 4.2, Table 5, Definition 4.7, pp. 21 and 34-36

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Completeness of the Theorem 4.9 reduction, for every responsiveness constant**
(arXiv:2602.09110v1, proof of Theorem 4.9, pp. 34-36, Section 4.2 and Table 5). Take the reduction
instance of a label CSP with `|Σ| ≥ 2` labels and parameters `η, K > 0`, `0 < ε < 1`,
`1 + ε ≤ M(1 − ε)`, `0 ≤ μ < 1`, `α, β ≥ 0`, `T ≥ 1`. For every labeling `z` there is an
`(α, β, μ)`-approximate responsive learning sequence whose Item 3 holds with every constant `c > 0`,
and whose average welfare is at least `η d(|Σ|M + K) + (1 + ε)|C| + (1 − δ) #sat(z)` with
`δ = εM/(M − 1 − ε)`. -/
theorem thm49_completeness_any_c (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι]
    (hL : 2 ≤ Fintype.card L) (cl : ι → Finset (Fin d × L)) (η M K ε α β μ : ℝ) (hη : 0 < η)
    (hK : 0 < K) (hε : 0 < ε) (hε1 : ε < 1) (hMε : 1 + ε ≤ M * (1 - ε)) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : Fin d → L) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
      (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
      (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x ∧
      (∀ c : ℝ, 0 < c → ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
        α * (T : ℝ) < (t₂ : ℝ) - t₁ →
        (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
          ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
        min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
          (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) ∧
      η * (d * (Fintype.card L * M + K)) + (1 + ε) * Fintype.card ι +
          (1 - ε * M / (M - 1 - ε)) *
            ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
        (wcspInstance d L ι cl η M K ε).seqWelfare T x := by
  sorry

end AutobidInapprox
