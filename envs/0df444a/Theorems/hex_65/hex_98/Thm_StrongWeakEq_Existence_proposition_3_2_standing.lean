-- Prove2me | Theorems.hex_65.hex_98.Thm_StrongWeakEq_Existence_proposition_3_2_standing
-- name    : StrongWeakEq.Existence.proposition_3_2_standing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:21:37.698594+00:00
-- url     : https://prove2.me/theorems/6598861c-9e7d-52a8-845e-81e680414b04
-- title:
--   Proposition 3.2 under (2.2)–(2.3) only: strict first-order gain implies strong equilibrium
-- statement:
--   A strengthened form of Proposition 3.2 in which the second-order regularity conditions of Lemma 3.2 are not assumed.
--
--   Let $S=\{1,\dots,N\}$, $D_i\subseteq E_i$ the admissible rows and $\mathcal Q=\{Q:Q_i\in D_i\ \forall i\}$. Assume only the standing assumptions: (2.2) $t\mapsto f(t,i,q)$ is continuous on $[0,\infty)$ for $q\in D_i$, and (2.3) for every $c>0$ the function $t\mapsto\sup_{i,\,q\in D_i,\,\|q\|\le c}|f(t,i,q)|$ has an integrable majorant on $[0,\infty)$. For $Q^*\in\mathcal Q$ let $\Gamma^{Q^*}(q)=f(0,i,q)+q\cdot F(Q^*)$ for a row $q$ in state $i$. If
--   $$\Gamma^{Q^*}(Q^*_i)>\Gamma^{Q^*}(Q_i)\qquad\text{for all } i\in S \text{ and } Q\in\mathcal Q \text{ with } Q_i\neq Q^*_i, \tag{3.21}$$
--   then $Q^*$ is a strong equilibrium: for every $i\in S$ and $Q\in\mathcal Q$ there is $\varepsilon>0$ such that
--   $$F(i,Q^*)\ \ge\ F(i,Q\otimes_{\varepsilon'}Q^*)\qquad\text{for all }0<\varepsilon'\le\varepsilon .$$
--
--   In the paper (p. 9, proof in Appendix A.3) the conclusion is derived from the second-order expansion of Lemma 3.2, which requires $f(\cdot,i,q)\in C^1$ with the remainder conditions (3.14)–(3.15). The statement here shows that the strict first-order condition (3.21) suffices under the standing assumptions alone; in particular, the strong half of Theorem 3.3 holds without the conditions of Lemma 3.2.
--
--   **Formalization Note** States are `Fin N`; $F$ is `payoff`, $F(i,Q\otimes_\varepsilon Q^*)$ is `concatPayoff`, and the strong-equilibrium condition is `IsStrongEquilibrium`.
-- source:
--   Y.-J. Huang and Z. Zhou, Strong and Weak Equilibria for Time-Inconsistent Stochastic Control in Continuous Time, arXiv:1809.09243v3, https://arxiv.org/abs/1809.09243 , p. 9, Proposition 3.2 (condition (3.21)); proof in Appendix A.3, pp. 24-26; strengthened: the conditions of Lemma 3.2 (p. 8) are dropped

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
namespace StrongWeakEq.Existence

/-- Proposition 3.2, p. 9, under the standing assumptions (2.1)–(2.3) only (the conditions of
Lemma 3.2 are dropped): if `Q* ∈ 𝒬` satisfies (3.21), `Γ^{Q*}(Q*ᵢ) > Γ^{Q*}(Qᵢ)` for all `i` and
`Q ∈ 𝒬` with `Qᵢ ≠ Q*ᵢ`, then `Q*` is a strong equilibrium. -/
theorem proposition_3_2_standing {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : Standing D f)
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ Controls D)
    (h321 : ∀ i, ∀ Q ∈ Controls D, Q i ≠ Qs i → Gamma f Qs i (Q i) < Gamma f Qs i (Qs i)) :
    IsStrongEquilibrium D f Qs := by sorry

end StrongWeakEq.Existence
