-- Prove2me | Theorems.hex_d4.hex_c8.Thm_AutobidInapprox_thm49_completeness
-- name    : AutobidInapprox.thm49_completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:12:31.192523+00:00
-- url     : https://prove2.me/theorems/d4c8c8ee-051f-5c7d-bec8-71a15587b3fe
-- title:
--   Theorem 4.9 completeness: a responsive sequence with $\mathrm{Wel}\ge(1+\varepsilon)|C|+(1-\varepsilon)\#\mathrm{sat}(z)+\dots$
-- statement:
--   This is the completeness (YES-case) half of the welfare gap in Theorem 4.9, for one fixed labeling. Item 3 of Definition 4.7 is read with a fixed responsiveness constant $c$.
--
--   **Setting.** Take a label CSP with $d$ variables, label set $\Sigma$ with $|\Sigma| \ge 2$, and clause set $\mathcal C$, where each clause $C$ is a set of variable–label pairs $(v, \ell)$. Consider the Theorem 4.9 reduction instance (Section 4.2, Table 5) with parameters $\eta, K > 0$, $0 < \varepsilon < 1$, and $M > 1 + \varepsilon$. Let $0 \le \mu < 1$, $\alpha, \beta \ge 0$, $T \ge 1$, and let $c > 0$ satisfy
--
--   $$
--   c\,\varepsilon\,(1-\mu) \le \mu M .
--   $$
--
--   **Statement.** For every labeling $z : [d] \to \Sigma$ there is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence $(m^{(t)}, x^{(t)})_{t \le T}$ on the reduction instance whose Item 3 holds with the constant $c$, and whose average welfare satisfies
--
--   $$
--   \mathrm{Wel} \;\ge\; \eta\, d\,(|\Sigma| M + K) + (1+\varepsilon)\,|\mathcal C| + (1-\varepsilon)\,\#\mathrm{sat}(z),
--   $$
--
--   where $\#\mathrm{sat}(z)$ is the number of clauses $C$ containing a pair $(v, z(v))$.
--
--   **Role.** Taking $z$ optimal gives $\mathrm{Wel} \ge \eta d(|\Sigma|M+K) + (1+\varepsilon)|\mathcal C| + (1-\varepsilon)\,\mathrm{OPT}(\mathcal C)$. Together with the soundness bound [thm49_soundness_params](p2m:theorem/edb9ca89-ca8b-51c6-8146-e9ff7db2932e), this is the welfare gap behind the inapproximability ratio of Theorem 4.9. The witness sequence is constant in time: the labels $(v, z(v))$ bid $M$ and the other labels bid $1$; the autobidder of a satisfied clause bids $M/(1+\varepsilon)$ and buys an $\varepsilon$ fraction of its incumbent item; the autobidder of an unsatisfied clause bids $M$ and buys both of its items; the incumbents bid $1$.
--
--   **Formalization Note.** The instance is `wcspInstance`, the sequence property is `IsResponsive`, and the second conjunct is Item 3 of `IsResponsive` with its constant fixed to `c`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (completeness direction), Section 4.2, Table 5, pp. 34-36

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Completeness of the Theorem 4.9 reduction** (arXiv:2602.09110v1, proof of Theorem 4.9,
pp. 34-36, Section 4.2 and Table 5, with Definition 4.7 Item 3 read with a fixed constant `c`). Take
the reduction instance of a label CSP with `|Σ| ≥ 2` labels, and parameters `η, K > 0`, `0 < ε < 1`,
`1 + ε < M`, `0 ≤ μ < 1`, a responsiveness constant `c > 0` with `c ε (1 − μ) ≤ μ M`, `α, β ≥ 0` and
`T ≥ 1`. For every labeling `z` there is an `(α, β, μ)`-approximate responsive learning sequence
whose Item 3 holds with the constant `c`, and whose average welfare is at least
`η d(|Σ|M + K) + (1 + ε)|C| + (1 − ε) #sat(z)`, where `#sat(z)` is the number of clauses satisfied
by `z`. -/
theorem thm49_completeness (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (hL : 2 ≤ Fintype.card L)
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hε1 : ε < 1) (hεM : 1 + ε < M) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hc : 0 < c)
    (hcμ : c * ε * (1 - μ) ≤ μ * M) (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : Fin d → L) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
      (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
      (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x ∧
      (∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
        α * (T : ℝ) < (t₂ : ℝ) - t₁ →
        (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
          ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
        min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
          (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) ∧
      η * (d * (Fintype.card L * M + K)) + (1 + ε) * Fintype.card ι +
          (1 - ε) * ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
        (wcspInstance d L ι cl η M K ε).seqWelfare T x := by
  sorry

end AutobidInapprox
