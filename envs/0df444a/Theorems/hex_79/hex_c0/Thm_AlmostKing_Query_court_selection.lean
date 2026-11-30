-- Prove2me | Theorems.hex_79.hex_c0.Thm_AlmostKing_Query_court_selection
-- name    : AlmostKing.Query.court_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:10.48066+00:00
-- url     : https://prove2.me/theorems/79c0d095-6340-4886-a195-99468504e3da
-- title:
--   Court selection: robust domination by small random courts
-- statement:
--   This lemma selects the **courts** of Lemma 7 and yields its Properties 3 and 4; it is used in place of the inheritance theorem (Theorem 13).
--
--   Fix $\eta\in(0,1)$. Then there are constants $\xi\in(0,\eta]$ and $K>0$ such that the following holds. Let $D$ be a directed graph on a finite vertex set $V$. Let $V_1,\dots,V_r\subseteq V$ be vertex classes. Let $\mathcal A$ be a set of ordered index pairs $(i,j)$ such that $(V_i,V_j)$ is $(\xi,q)$-lower-regular in $D$ for each of them, for some $q\in(0,1]$. In other words,
--   $$e_D(X',Y')\ \ge\ (1-\xi)\,q\,|X'|\,|Y'|\qquad\text{whenever }X'\subseteq V_i,\ Y'\subseteq V_j,\ |X'|\ge\xi|V_i|,\ |Y'|\ge\xi|V_j|.$$
--   Let $L$ be an integer with $L\ge K/q$, $L\le|V_i|$ for every $i$, and $r<e^{L}$. Then there are subsets $A_i\subseteq V_i$ with $|A_i|=L$ for all $i$ such that, for every $(i,j)\in\mathcal A$ and every $Z\subseteq A_i$ with $|Z|\ge\eta L$,
--   $$|N_D^+(Z)\cap V_j|\ \ge\ (1-\eta)\,|V_j|.$$
--
--   This is the court property (Property 4 of Lemma 7, illustrated in Figure 1 of the source) with courts of size $\Theta(1/q)$ (Property 3). The source derives it from the Gerke–Kohayakawa–Rödl–Steger inheritance theorem (Theorem 13). This lemma isolates exactly the consequence used there, so that Lemma 7 follows from the sparse regularity lemma (Theorem 12) together with this statement.
--
--   **Formalization Note** The arcs of $\mathcal A$ are given as an arbitrary relation `arcs` on `Fin r`; lower-regularity uses the platform predicate `IsLowerRegular` with non-strict thresholds, and $N_D^+(Z)$ is `outNbhdSet D Z`.
-- source:
--   Alaoui, Lachish, Mande, A King for Almost Everyone (STOC 2027 #472), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/472.pdf, p. 10, proof of Lemma 7, Properties 3 and 4 (consequence of Theorem 13 used there)

import Mathlib
import Definitions.hex_be.hex_c7.Def_AlmostKing_Query_Regularity

namespace AlmostKing.Query

/-- Court selection (substitute for the use of Theorem 13 in Lemma 7, Properties 3–4, p. 10). -/
theorem court_selection : ∀ η : ℝ, 0 < η → η < 1 →
    ∃ ξ K : ℝ, 0 < ξ ∧ ξ ≤ η ∧ 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) (r : ℕ)
      (groups : Fin r → Finset V) (arcs : Fin r → Fin r → Prop) (q : ℝ), 0 < q → q ≤ 1 →
      (∀ i j, arcs i j → IsLowerRegular D.Adj ξ q (groups i) (groups j)) →
      ∀ L : ℕ, K / q ≤ (L : ℝ) → (∀ i, L ≤ (groups i).card) → (r : ℝ) < Real.exp L →
      ∃ A : Fin r → Finset V, (∀ i, A i ⊆ groups i ∧ (A i).card = L) ∧
        ∀ i j, arcs i j → ∀ Z : Finset V, Z ⊆ A i → η * L ≤ (Z.card : ℝ) →
          (1 - η) * ((groups j).card : ℝ) ≤ (((outNbhdSet D Z) ∩ groups j).card : ℝ) := by sorry

end AlmostKing.Query
