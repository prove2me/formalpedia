-- Prove2me | Theorems.hex_88.hex_41.Thm_AutobidInapprox_thm49_clause_forced_M
-- name    : AutobidInapprox.thm49_clause_forced_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:34:07.323649+00:00
-- url     : https://prove2.me/theorems/8841da36-7cb6-5847-aa48-93eab45f7f5f
-- title:
--   Theorem 4.9: a clause autobidder with ratio $\ge 1+s$ is forced to $M$
-- statement:
--   This is the step of the soundness proof of Theorem 4.9 where an unsatisfied clause autobidder is forced to the maximal multiplier. It is stated on the reduction instance itself, with Item 3 of Definition 4.7 read with a fixed responsiveness constant $c$.
--
--   **Setting.** Consider the Theorem 4.9 reduction instance (Section 4.2, Table 5): label assignment gadgets scaled by $\eta$, together with, for each clause $C$, a clause autobidder, an incumbent, a clause item and an incumbent clause item. Its parameters satisfy
--
--   $$
--   \eta, K, \varepsilon > 0, \qquad 1 + \varepsilon < M, \qquad \mu < 1, \qquad \alpha \ge 0 .
--   $$
--
--   Let $(m^{(t)}, x^{(t)})_{t \le T}$ be an $(\alpha, \beta, \mu)$-approximate responsive learning sequence. Assume that Item 3 of Definition 4.7 holds with the constant $c$: for every $s' > 0$, every autobidder $i$ and all rounds $t_1, t_2 \in [T]$ with $t_2 - t_1 > \alpha T$ and $r^{(\tau)}_i \ge 1 + s'$ for all $\tau \in [t_1, t_2 - 1]$,
--
--   $$
--   \frac{1}{t_2 - t_1} \sum_{\tau = t_1 + 1}^{t_2} m^{(\tau)}_i \;\ge\; \min\{M, (1 + c s')\, m_{\mathrm{safe}, i}\}.
--   $$
--
--   Let $s > 0$ satisfy
--
--   $$
--   1 + c s = \frac{1 + \varepsilon}{1 - \mu}.
--   $$
--
--   **Statement.** Let $t_1 \in [T]$ with $T - t_1 > \alpha T$. Suppose the cumulative value-to-payment ratio of the clause autobidder of $C$ satisfies $r^{(\tau)}_C \ge 1 + s$ for every $\tau \in [t_1, T-1]$. Then
--
--   $$
--   m^{(\tau)}_C = M \qquad \text{for every } \tau \in [t_1 + 1, T].
--   $$
--
--   **Role.** This is the case in the proof (pp. 35-36) where the ratio inequality (20) fails from round $t_1$ on. The safe multiplier of the clause autobidder is $m_{\mathrm{safe}, C} = (1 - \mu) M / (1 + \varepsilon)$, so $(1 + cs)\, m_{\mathrm{safe}, C} = M$. Item 3 then forces the average multiplier on $(t_1, T]$ to be at least $M$, and since every multiplier is at most $M$, each one equals $M$. In those rounds the clause autobidder bids $M \cdot \frac{1+\varepsilon}{M} = 1 + \varepsilon$ on the incumbent clause item, which feeds the incumbent tail bound.
--
--   **Formalization Note.** The instance is `wcspInstance`, and the clause autobidder of clause `C` is `Sum.inr (C, 0)`. The hypothesis `h3` is Item 3 of `IsResponsive` with its constant fixed to `c`. Under the definition as written, `c` is chosen per sequence (see the mission discussion), which is why it is made explicit here.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 Item 3 (p. 21) and proof of Theorem 4.9, case where (20) fails (pp. 35-36)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A clause autobidder with a high value-to-payment ratio is driven to `M`** (arXiv:2602.09110v1,
proof of Theorem 4.9, pp. 35-36, the case where (20) fails, with Definition 4.7 Item 3 read with a
fixed constant `c`). On the Theorem 4.9 reduction instance, let `(m, x)` be an `(α, β, μ)`-approximate
responsive learning sequence whose Item 3 holds with the constant `c`, where
`1 + c s = (1 + ε)/(1 − μ)` for some `s > 0`. If the cumulative value-to-payment ratio of the clause
autobidder of clause `C` stays at least `1 + s` in all rounds `τ ∈ [t₁, T − 1]` and `T − t₁ > αT`,
then the clause autobidder uses the maximal multiplier `M` in every round `τ ∈ [t₁ + 1, T]`. -/
theorem thm49_clause_forced_M (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ : μ < 1) (hα : 0 ≤ α) (hs : 0 < s)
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
    ∀ τ ∈ Finset.Icc (t₁ + 1) T, m τ (Sum.inr (C, 0)) = M := by
  sorry

end AutobidInapprox
