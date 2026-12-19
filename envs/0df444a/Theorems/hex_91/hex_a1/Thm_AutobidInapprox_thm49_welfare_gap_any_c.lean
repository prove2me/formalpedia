-- Prove2me | Theorems.hex_91.hex_a1.Thm_AutobidInapprox_thm49_welfare_gap_any_c
-- name    : AutobidInapprox.thm49_welfare_gap_any_c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:22:34.606552+00:00
-- url     : https://prove2.me/theorems/91a17b00-3059-5b01-a008-cad9e7a42c18
-- title:
--   Theorem 4.9 welfare gap for every $c$: YES $\Rightarrow \mathrm{Wel}\ge 2|C|$, NO $\Rightarrow \mathrm{Wel}\le|C|(1+\gamma+O(\varepsilon))$
-- statement:
--   This is the instance-level welfare gap of Theorem 4.9 with the parameter choices of its proof (pp. 34-36). The YES-case witness satisfies the responsiveness requirement (Item 3 of Definition 4.7) for every constant $c > 0$ simultaneously.
--
--   **Setting.** Take a label CSP with $d \ge 1$ variables, label set $\Sigma$ with $|\Sigma| \ge 2$, and clause set $\mathcal C$ with $|\mathcal C| \ge 1$. Let $0 < \varepsilon < 1/3$, and choose the parameters as in the paper:
--
--   $$
--   M = \frac1\varepsilon, \qquad \lambda = \frac{2d}{\varepsilon}, \qquad K = \frac{\lambda M(|\Sigma|-1)}{\varepsilon}, \qquad \eta = \frac{\varepsilon |\mathcal C|}{d(|\Sigma| M + K)},
--   $$
--
--   $$
--   \beta = \min\{\varepsilon^2, \eta M\}, \qquad \mu = \varepsilon^2 .
--   $$
--
--   Let $\alpha \ge 0$, $\gamma\in\mathbb R$ and $T \ge 1$. All sequences below are $(\alpha,\beta,\mu)$-approximate responsive learning sequences of length $T$ on the Theorem 4.9 reduction instance.
--
--   **Statement.**
--
--   1. **(YES case.)** If some labeling satisfies every clause, then some such sequence satisfies Item 3 with every constant $c>0$ and has average welfare
--   $$
--   \mathrm{Wel} \;\ge\; 2\,|\mathcal C|.
--   $$
--   2. **(NO case.)** Let $c > 0$ with $c\varepsilon \le 1$, and define $s$ by $1 + cs = (1+\varepsilon)/(1-\varepsilon^2)$. If every labeling satisfies at most $\gamma |\mathcal C|$ clauses, then every such sequence whose Item 3 holds with the constant $c$ has average welfare
--   $$
--   \mathrm{Wel} \;\le\; |\mathcal C|\,(1 + \gamma + E), \qquad E = 4\varepsilon + \varepsilon(1+\varepsilon) + \frac{2\varepsilon}{c(1-\varepsilon)} + \alpha + \frac1T + s + 3\varepsilon(1+s).
--   $$
--
--   **Role.** For a fixed $c$, $E = O(\varepsilon) + \alpha + 1/T$. With Feige's MaxCover gap (Theorem 4.2), $\gamma = 1-1/e+\delta$ in the NO case, so the welfare ratio between the two cases tends to $2/(2-1/e) = 2e/(2e-1)$, the factor of Theorem 4.9. Unlike the [fixed-constant version](p2m:theorem/7b20cd7a-84ea-5fa8-a700-2a0f72a5e9e6), the YES witness does not depend on $c$. The gap is therefore valid for every responsiveness constant with $c\varepsilon \le 1$; in particular it applies to any fixed $c$ once $\varepsilon \le 1/c$.
--
--   **Formalization Note.** The instance is `wcspInstance`. Item 3 is stated for all constants `c > 0` in the YES case and with the given constant `c` as a hypothesis in the NO case.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, parameter choices and final welfare display (pp. 34-36), combined with Theorem 4.2 (Feige)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare gap of the Theorem 4.9 reduction, YES witness for every responsiveness constant**
(arXiv:2602.09110v1, proof of Theorem 4.9, pp. 34-36, final display). With the paper's parameters
`M = 1/ε`, `λ = 2d/ε`, `K = λM(|Σ|−1)/ε`, `η = ε|C|/(d(|Σ|M+K))`, `β = min(ε², ηM)`, `μ = ε²`,
and `0 < ε < 1/3`:
(YES) if some labeling satisfies every clause, some `(α, β, μ)`-approximate responsive sequence
whose Item 3 holds with every constant `c > 0` has average welfare at least `2|C|`;
(NO) for `0 < c` with `cε ≤ 1` and `1 + cs = (1+ε)/(1−ε²)`, if every labeling satisfies at most
`γ|C|` clauses, every responsive sequence whose Item 3 holds with `c` has average welfare at most
`|C|(1 + γ + E)` with `E = 4ε + ε(1+ε) + 2ε/(c(1−ε)) + α + 1/T + s + 3ε(1+s)`. -/
theorem thm49_welfare_gap_any_c (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (hd : 1 ≤ d) (hS : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι)
    (cl : ι → Finset (Fin d × L)) (ε α γ : ℝ) (hε : 0 < ε) (hε3 : ε < 1 / 3) (hα : 0 ≤ α)
    (M lam K η β μ : ℝ) (hM : M = 1 / ε) (hlam : lam = 2 * d / ε)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = ε * Fintype.card ι / (d * (Fintype.card L * M + K)))
    (hβ : β = min (ε ^ 2) (η * M)) (hμ : μ = ε ^ 2) (T : ℕ) (hT : 1 ≤ T) :
    ((∃ z : Fin d → L, ∀ C, ∃ p ∈ cl C, z p.1 = p.2) →
      ∃ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
        (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
        (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x ∧
        (∀ c : ℝ, 0 < c → ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T,
          ∀ t₂ ∈ Finset.Icc 1 T, α * (T : ℝ) < (t₂ : ℝ) - t₁ →
          (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
            ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
          min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
            (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) ∧
        2 * Fintype.card ι ≤ (wcspInstance d L ι cl η M K ε).seqWelfare T x) ∧
    (∀ c s : ℝ, 0 < c → c * ε ≤ 1 → 1 + c * s = (1 + ε) / (1 - ε ^ 2) →
      (∀ z : Fin d → L,
        ((Finset.univ.filter (fun C => ∃ p ∈ cl C, z p.1 = p.2)).card : ℝ) ≤
          γ * Fintype.card ι) →
      ∀ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
        (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
        (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x →
        (∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
          α * (T : ℝ) < (t₂ : ℝ) - t₁ →
          (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
            ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
          min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
            (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) →
        (wcspInstance d L ι cl η M K ε).seqWelfare T x ≤
          Fintype.card ι * (1 + γ + (4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α +
            1 / (T : ℝ) + s + 3 * ε * (1 + s)))) := by
  sorry

end AutobidInapprox
