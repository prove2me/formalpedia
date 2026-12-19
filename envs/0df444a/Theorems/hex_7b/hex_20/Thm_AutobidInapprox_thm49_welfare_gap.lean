-- Prove2me | Theorems.hex_7b.hex_20.Thm_AutobidInapprox_thm49_welfare_gap
-- name    : AutobidInapprox.thm49_welfare_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:16:02.815581+00:00
-- url     : https://prove2.me/theorems/7b20cd7a-84ea-5fa8-a700-2a0f72a5e9e6
-- title:
--   Theorem 4.9 welfare gap: YES $\Rightarrow \mathrm{Wel}\ge(2+\varepsilon)|C|$, NO $\Rightarrow \mathrm{Wel}\le|C|(1+\gamma+O(\varepsilon))$
-- statement:
--   This is the instance-level welfare gap of Theorem 4.9, with the parameter choices of its proof (pp. 34-36). Item 3 of Definition 4.7 is read with a fixed responsiveness constant $c$.
--
--   **Setting.** Take a label CSP with $d \ge 1$ variables, label set $\Sigma$ with $|\Sigma| \ge 2$, and clause set $\mathcal C$ with $|\mathcal C| \ge 1$. Let $0 < \varepsilon < 1/2$, and let $c > 0$ satisfy $c(1-\varepsilon^2) \le 1$. Choose the parameters as in the paper:
--
--   $$
--   M = \frac1\varepsilon, \qquad \lambda = \frac{2d}{\varepsilon}, \qquad K = \frac{\lambda M(|\Sigma|-1)}{\varepsilon}, \qquad \eta = \frac{\varepsilon |\mathcal C|}{d(|\Sigma| M + K)},
--   $$
--
--   $$
--   \beta = \min\{\varepsilon^2, \eta M\}, \qquad \mu = \varepsilon^2, \qquad 1 + cs = \frac{1+\varepsilon}{1-\varepsilon^2}.
--   $$
--
--   Let $\alpha \ge 0$, $\gamma \in \mathbb R$ and $T \ge 1$. On the Theorem 4.9 reduction instance, consider $(\alpha,\beta,\mu)$-approximate responsive learning sequences of length $T$ whose Item 3 holds with the constant $c$.
--
--   **Statement.**
--
--   1. **(YES case.)** If some labeling satisfies every clause, then some such sequence has average welfare
--   $$
--   \mathrm{Wel} \;\ge\; (2+\varepsilon)\,|\mathcal C|.
--   $$
--   2. **(NO case.)** If every labeling satisfies at most $\gamma |\mathcal C|$ clauses, then every such sequence has average welfare
--   $$
--   \mathrm{Wel} \;\le\; |\mathcal C|\,\big(1 + \gamma + E\big), \qquad E = 4\varepsilon + \varepsilon(1+\varepsilon) + \frac{2\varepsilon}{c(1-\varepsilon)} + \alpha + \frac1T + s + 3\varepsilon(1+s).
--   $$
--
--   **Role.** For a fixed $c$, $s = \Theta(\varepsilon)$, so $E = O(\varepsilon) + \alpha + 1/T$. With Feige's MaxCover gap (Theorem 4.2), $\gamma = 1 - 1/e + \delta$ in the NO case. The ratio between the two cases then tends to
--   $$
--   \frac{2}{2 - 1/e} = \frac{2e}{2e-1}
--   $$
--   as $\varepsilon, \delta, \alpha, 1/T \to 0$. This is the inapproximability factor of Theorem 4.9.
--
--   **Formalization Note.** The instance is `wcspInstance`, and Item 3 with the constant fixed to `c` appears as an explicit conjunct (YES case) and hypothesis (NO case). The condition $c(1-\varepsilon^2) \le 1$ is needed for the YES witness: a satisfied clause's autobidder keeps the bid $M/(1+\varepsilon)$ only if the responsiveness constant is not too large.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, parameter choices and final welfare display (pp. 34-36), combined with Theorem 4.2 (Feige)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare gap of the Theorem 4.9 reduction** (arXiv:2602.09110v1, proof of Theorem 4.9,
pp. 34-36, final display, with Definition 4.7 Item 3 read with a fixed constant `c`). With the
paper's parameters `M = 1/ε`, `λ = 2d/ε`, `K = λM(|Σ|−1)/ε`, `η = ε|C|/(d(|Σ|M+K))`,
`β = min(ε², ηM)`, `μ = ε²`, `0 < ε < 1/2`, `0 < c` with `c(1 − ε²) ≤ 1` and
`1 + cs = (1+ε)/(1−ε²)`:
(YES) if some labeling satisfies every clause, some `(α, β, μ)`-approximate responsive sequence
whose Item 3 holds with `c` has average welfare at least `(2 + ε)|C|`;
(NO) if every labeling satisfies at most `γ|C|` clauses, every such sequence has average welfare at
most `|C|(1 + γ + E)` with `E = 4ε + ε(1+ε) + 2ε/(c(1−ε)) + α + 1/T + s + 3ε(1+s)`. -/
theorem thm49_welfare_gap (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (hd : 1 ≤ d) (hS : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι)
    (cl : ι → Finset (Fin d × L)) (ε c s α γ : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hc : 0 < c)
    (hc1 : c * (1 - ε ^ 2) ≤ 1) (hcs : 1 + c * s = (1 + ε) / (1 - ε ^ 2)) (hα : 0 ≤ α)
    (M lam K η β μ : ℝ) (hM : M = 1 / ε) (hlam : lam = 2 * d / ε)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = ε * Fintype.card ι / (d * (Fintype.card L * M + K)))
    (hβ : β = min (ε ^ 2) (η * M)) (hμ : μ = ε ^ 2) (T : ℕ) (hT : 1 ≤ T) :
    ((∃ z : Fin d → L, ∀ C, ∃ p ∈ cl C, z p.1 = p.2) →
      ∃ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
        (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
        (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x ∧
        (∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
          α * (T : ℝ) < (t₂ : ℝ) - t₁ →
          (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
            ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
          min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
            (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) ∧
        (2 + ε) * Fintype.card ι ≤ (wcspInstance d L ι cl η M K ε).seqWelfare T x) ∧
    ((∀ z : Fin d → L,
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
