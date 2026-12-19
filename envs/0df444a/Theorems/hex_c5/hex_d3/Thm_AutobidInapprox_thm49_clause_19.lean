-- Prove2me | Theorems.hex_c5.hex_d3.Thm_AutobidInapprox_thm49_clause_19
-- name    : AutobidInapprox.thm49_clause_19
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:39:55.262608+00:00
-- url     : https://prove2.me/theorems/c5d31d05-8db8-577a-87d3-446760b70b35
-- title:
--   Inequality (19) of Theorem 4.9 on the reduction instance, all cases
-- statement:
--   This is inequality (19) of the soundness proof of Theorem 4.9, proved on the reduction instance itself for every clause and in all cases. Item 3 of Definition 4.7 is read with a fixed responsiveness constant $c$.
--
--   **Setting.** Consider the Theorem 4.9 reduction instance (Section 4.2, Table 5) with parameters
--
--   $$
--   \eta, K, \varepsilon > 0, \qquad 1 + \varepsilon < M, \qquad \alpha \ge 0, \qquad \mu = \varepsilon^2 < 1, \qquad \beta \le \varepsilon^2 .
--   $$
--
--   Let $s > 0$ satisfy
--
--   $$
--   1 + cs = \frac{1+\varepsilon}{1-\mu}, \qquad (1+s)(1+\varepsilon) - \frac{1+\varepsilon}{M} \ge 1 .
--   $$
--
--   Let $(m^{(t)}, x^{(t)})_{t \le T}$ be an $(\alpha, \beta, \mu)$-approximate responsive learning sequence whose Item 3 holds with the constant $c$. For a clause $C$ and a round $\tau$, write:
--
--   - $x_\tau$ for the fraction of the incumbent clause item of $C$ won by the clause autobidder of $C$;
--   - $p_\tau$ for the price of the clause item of $C$, the highest competing bid $\max_{i' \neq C} m^{(\tau)}_{i'} v_{i', C}$.
--
--   **Statement.** For every clause $C$,
--
--   $$
--   \sum_{\tau=1}^{T} x_\tau \;\ge\; T - (1+s)\sum_{\tau=1}^{T} p_\tau - \Big((1+s)(1+\varepsilon) - \frac{1+\varepsilon}{M} - 1 + 2\varepsilon + \alpha\Big)\,T - 1 .
--   $$
--
--   Dividing by $T$ gives (19): the clause autobidder wins the incumbent item on average at least $1 - (1+s)\bar p_C - O(\varepsilon + s + \alpha) - 1/T$, where $\bar p_C$ is the average price of its clause item.
--
--   **Role.** Inequality (19) is the core of the soundness analysis of Theorem 4.9. A low average clause-item price $\bar p_C$, which means the labels active in $C$ bid low, forces the clause autobidder to take the incumbent item. That item is worth only $(1+\varepsilon)/M$ to it instead of $1$ to the incumbent, so welfare is lost. Combined with the per-round CSP bound, this yields the welfare upper bound of the NO case.
--
--   **Formalization Note.** The instance is `wcspInstance`, and $p_\tau$ is `highestOther (m τ) (Sum.inr (C, 0)) (Sum.inr (C, 0))`. The hypothesis `h3` is Item 3 of `IsResponsive` with its constant fixed to `c`. The paper's argument needs $c$ fixed; see the mission discussion and `thm49_small_c_escape`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 Item 3 (p. 21) and proof of Theorem 4.9, inequalities (17)-(20) and (19) (pp. 34-36)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Inequality (19) on the Theorem 4.9 instance** (arXiv:2602.09110v1, proof of Theorem 4.9,
pp. 34-36, with Definition 4.7 Item 3 read with a fixed constant `c`). Let `μ = ε²`, `β ≤ ε²`,
`1 + c s = (1 + ε)/(1 − μ)` with `s > 0`, and `(1 + s)(1 + ε) − (1 + ε)/M ≥ 1`. For every responsive
learning sequence on the reduction instance whose Item 3 holds with the constant `c`, and every
clause `C`, writing `x_τ` for the fraction of the incumbent clause item of `C` won by the clause
autobidder and `p_τ` for the price of the clause item of `C` in round `τ`,
`Σ_{τ ≤ T} x_τ ≥ T − (1 + s) Σ_{τ ≤ T} p_τ − ((1 + s)(1 + ε) − (1 + ε)/M − 1 + 2ε + α) T − 1`. -/
theorem thm49_clause_19 (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμε : μ = ε ^ 2) (hμ : μ < 1) (hβε : β ≤ ε ^ 2) (hα : 0 ≤ α) (hs : 0 < s)
    (hcs : 1 + c * s = (1 + ε) / (1 - μ))
    (hcM : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i)
    (C : ι) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T,
          (wcspInstance d L ι cl η M K ε).highestOther (m τ) (Sum.inr (C, 0)) (Sum.inr (C, 0))
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α) * T - 1 ≤
      ∑ τ ∈ Finset.Icc 1 T, x τ (Sum.inr (C, 0)) (Sum.inr (C, 1)) := by
  sorry

end AutobidInapprox
