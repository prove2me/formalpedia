-- Prove2me | Theorems.hex_5d.hex_ff.Thm_AutobidInapprox_thm49_small_c_escape
-- name    : AutobidInapprox.thm49_small_c_escape
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:29:46.956026+00:00
-- url     : https://prove2.me/theorems/5dffbd0e-d0d7-53fd-a947-672ba9a3210b
-- title:
--   A per-sequence responsiveness constant defeats Theorem 4.9's soundness
-- statement:
--   This result shows that in Definition 4.7, Item 3, the responsiveness constant $c$ can be chosen separately for each sequence, and that this choice breaks the soundness step of Theorem 4.9. That step uses Item 3 with a fixed constant $c$ to force every clause autobidder whose clause is unsatisfied up to the multiplier $M$.
--
--   **Instance.** Consider the Theorem 4.9 reduction instance (Section 4.2, Table 5) for the smallest interesting label CSP:
--
--   - one variable with labels $\sigma \in \{0, 1\}$;
--   - two clauses $C_0 = \{(0,0)\}$ and $C_1 = \{(0,1)\}$, where clause $C_\sigma$ says "the variable has label $\sigma$".
--
--   Each labeling satisfies exactly one clause, so the optimum of the CSP is $1$.
--
--   The instance contains:
--
--   - the label assignment gadget scaled by $\eta$, with two label autobidders, one private item per label, and the shared item;
--   - for each clause $C$, a clause autobidder and an incumbent autobidder, with a clause item and an incumbent clause item.
--
--   Fix parameters with
--
--   $$
--   \eta, K, \varepsilon > 0, \qquad 1 + \varepsilon < M, \qquad 0 < \mu < 1, \qquad \alpha, \beta \ge 0, \qquad T \ge 1 .
--   $$
--
--   **Statement.** There is an $(\alpha, \beta, \mu)$-approximate responsive learning sequence $(m^{(t)}, x^{(t)})_{t \le T}$ (Definition 4.7, with some constant $c > 0$ in Item 3) on this instance with the following properties:
--
--   1. in every round both label autobidders use the multiplier
--   $$
--   m_L = \frac{2M + K}{2 + K} < M ;
--   $$
--   2. in every round each incumbent wins its whole incumbent clause item;
--   3. the average welfare is
--   $$
--   \mathrm{Wel} = \eta\,(2M + K) + 2\,(2 + \varepsilon).
--   $$
--
--   The first term of the welfare is the full welfare of the label gadget. Each clause block contributes $2 + \varepsilon$, the value of a satisfied clause in the completeness analysis. This happens even though no label reaches $M$ and at most one of the two clauses can be satisfied.
--
--   **Role.** The soundness analysis of Theorem 4.9 (pp. 34-36) argues as follows:
--
--   - an unsatisfied clause autobidder has value-to-payment ratio about $M(1+\varepsilon)$;
--   - by Item 3 it must therefore raise its average multiplier to $\min\{M, (1+cs)\,m_{\mathrm{safe}}\}$, where $1 + cs = (1+\varepsilon)/(1-\mu)$ and $s = \Theta(\varepsilon)$;
--   - this takes the incumbent clause item away from the incumbent and loses welfare.
--
--   That argument treats $c$ as a fixed constant. Under Definition 4.7 as written, $c$ is existentially quantified per sequence. With $c$ small enough, the clause autobidder can stay at $M/(1+\varepsilon)$. There it never outbids the incumbent, and Item 3 is still satisfied. So the YES/NO welfare gap of the reduction disappears under this reading of the definition.
--
--   **Formalization Note.** The instance is `wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε`. Clause autobidders are `Sum.inr (c, 0)` and incumbents are `Sum.inr (c, 1)`. Responsiveness is `Instance.IsResponsive`, whose Item 3 begins with `∃ c : ℝ, 0 < c ∧ …`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 Item 3 (p. 21), Section 4.2 and Table 5 (p. 22), proof of Theorem 4.9 (pp. 34-36)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A per-sequence responsiveness constant defeats the soundness of Theorem 4.9's reduction**
(arXiv:2602.09110v1, Definition 4.7 Item 3, p. 21, and the proof of Theorem 4.9, pp. 34-36, which
treats the constant `c` of Item 3 as fixed: "`s > 0` is such that `1 + cs = (1+ε)/(1−μ)` (… `s = Θ(ε)`)").
Take the Theorem 4.9 reduction instance for one variable with two labels `σ ∈ {0, 1}` and two clauses
`C_σ = {(0, σ)}` ("the variable has label `σ`"), so at most one clause can be satisfied. Let `η, K > 0`,
`ε > 0`, `1 + ε < M`, `0 < μ < 1`, `α, β ≥ 0` and `T ≥ 1`. Then there is an
`(α, β, μ)`-approximate responsive learning sequence (Definition 4.7, with a responsiveness constant
`c > 0` chosen for this sequence) in which both labels keep the multiplier
`(2M + K)/(2 + K) < M`, both incumbents keep their incumbent clause items, and the average welfare is
`η(2M + K) + 2(2 + ε)`, the welfare of the label gadget plus `2 + ε` for each of the two clauses. -/
theorem thm49_small_c_escape (η M K ε μ α β : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ)
      (x : ℕ → (Fin 1 × Fin 2) ⊕ (Fin 2 × Fin 2) → (Fin 1 × Option (Fin 2)) ⊕ (Fin 2 × Fin 2) → ℝ),
      (wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε).IsResponsive T α β μ m x ∧
      (∀ t σ, m t (Sum.inl (0, σ)) = (2 * M + K) / (2 + K)) ∧
      (∀ t c, x t (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1) ∧
      (wcspInstance 1 (Fin 2) (Fin 2) (fun c => {(0, c)}) η M K ε).seqWelfare T x =
        η * (2 * M + K) + 2 * (2 + ε) := by
  sorry

end AutobidInapprox
