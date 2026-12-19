-- Prove2me | Theorems.hex_96.hex_3b.Thm_AutobidInapprox_thm49_clause_tail
-- name    : AutobidInapprox.thm49_clause_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:36:53.564457+00:00
-- url     : https://prove2.me/theorems/963bdc65-2bdf-51a0-9d95-5a0fc535294b
-- title:
--   Theorem 4.9: incumbent tail bound $\sum_{\tau>t_1}(1-x_\tau)\le(\mu t_1+\beta T)/\varepsilon$ on the instance
-- statement:
--   This is the incumbent tail bound in the soundness proof of Theorem 4.9, stated on the reduction instance itself, with Item 3 of Definition 4.7 read with a fixed responsiveness constant $c$.
--
--   **Setting.** Consider the Theorem 4.9 reduction instance (Section 4.2, Table 5), with parameters
--
--   $$
--   \eta, K, \varepsilon > 0, \qquad 1 + \varepsilon < M, \qquad 0 \le \mu < 1, \qquad \alpha \ge 0 .
--   $$
--
--   Let $(m^{(t)}, x^{(t)})_{t \le T}$ be an $(\alpha, \beta, \mu)$-approximate responsive learning sequence whose Item 3 holds with the constant $c$. Let $s > 0$ satisfy
--
--   $$
--   1 + cs = \frac{1+\varepsilon}{1-\mu} .
--   $$
--
--   Fix a clause $C$ and write $x_\tau$ for the fraction of the incumbent clause item of $C$ won by the clause autobidder of $C$ in round $\tau$. Let $t_1 \in [T]$ with $T - t_1 > \alpha T$, and assume that the cumulative value-to-payment ratio of the clause autobidder satisfies $r^{(\tau)}_C \ge 1 + s$ for all $\tau \in [t_1, T-1]$.
--
--   **Statement.** Then
--
--   $$
--   \sum_{\tau = t_1 + 1}^{T} (1 - x_\tau) \;\le\; \frac{\mu t_1 + \beta T}{\varepsilon} .
--   $$
--
--   In particular, for the paper's choice $\mu = \varepsilon^2$ and $\beta \le \varepsilon^2$,
--
--   $$
--   \sum_{\tau = t_1 + 1}^{T} (1 - x_\tau) \;\le\; 2 \varepsilon T .
--   $$
--
--   **Role.** This is the step of the proof (p. 36) that bounds the time the incumbent keeps its item after round $t_1$, in the case where (20) fails. The clause autobidder bids $M$ in every round after $t_1$, so it bids $1 + \varepsilon$ on the incumbent item. In every round where the incumbent still wins, it therefore pays $1 + \varepsilon$ per unit for value $1$. The incumbent's approximate RoS constraint can absorb this overpayment only for about $(\mu t_1 + \beta T)/\varepsilon$ rounds. This bound feeds the main case of (19).
--
--   **Formalization Note.** The instance is `wcspInstance`. The clause autobidder is `Sum.inr (C, 0)` and the incumbent clause item is `Sum.inr (C, 1)`. The hypothesis `h3` is Item 3 of `IsResponsive` with its constant fixed to `c`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 Item 3 (p. 21) and proof of Theorem 4.9, incumbent RoS step (p. 36)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Incumbent tail bound on the Theorem 4.9 instance** (arXiv:2602.09110v1, proof of Theorem 4.9,
p. 36, with Definition 4.7 Item 3 read with a fixed constant `c`). Under the hypotheses of
`thm49_clause_forced_M` (the clause autobidder of `C` keeps a value-to-payment ratio at least
`1 + s` on `[t₁, T − 1]`, where `1 + c s = (1 + ε)/(1 − μ)`), the fraction `x_τ` of the incumbent
clause item of `C` won by the clause autobidder satisfies
`Σ_{τ = t₁+1}^{T} (1 − x_τ) ≤ (μ t₁ + β T)/ε`, and `Σ_{τ = t₁+1}^{T} (1 − x_τ) ≤ 2εT` when
`μ = ε²` and `β ≤ ε²`. -/
theorem thm49_clause_tail (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ0 : 0 ≤ μ) (hμ : μ < 1) (hα : 0 ≤ α) (hs : 0 < s)
    (hcs : 1 + c * s = (1 + ε) / (1 - μ)) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i)
    (C : ι) (t₁ : ℕ) (ht₁ : t₁ ∈ Finset.Icc 1 T) (hlong : α * (T : ℝ) < (T : ℝ) - t₁)
    (hr : ∀ τ ∈ Finset.Icc t₁ (T - 1),
      ENNReal.ofReal (1 + s) ≤ (wcspInstance d L ι cl η M K ε).ratio m x (Sum.inr (C, 0)) τ) :
    ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (C, 0)) (Sum.inr (C, 1))) ≤ (μ * t₁ + β * T) / ε ∧
      (μ = ε ^ 2 → β ≤ ε ^ 2 →
        ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (C, 0)) (Sum.inr (C, 1))) ≤ 2 * ε * T) := by
  sorry

end AutobidInapprox
