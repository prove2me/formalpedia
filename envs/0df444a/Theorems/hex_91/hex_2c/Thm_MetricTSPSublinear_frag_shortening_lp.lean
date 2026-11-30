-- Prove2me | Theorems.hex_91.hex_2c.Thm_MetricTSPSublinear_frag_shortening_lp
-- name    : MetricTSPSublinear.frag_shortening_lp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:06:31.88313+00:00
-- url     : https://prove2.me/theorems/912c8a6c-bf38-568a-b3bc-8b05f6fa31a0
-- title:
--   Sec 9.4: fragment shortenings form an LP with $|E_F|$ variables and $O(|F|^2)$ constraints
-- statement:
--   The LP formulation of fragment shortenings in Section 9.4 (Subquadratic Time) of Azarmehr–Behnezhad: "For computing local solutions, since the subproblems involve $\tilde O(n^{a_0})$ vertices, we can use standard polynomial-time LP solvers: Computing the optimal shortening of a fragment that satisfies (10) can be expressed as an LP with $\tilde O(n^{a_0})$ variables and $\tilde O(n^{2a_0})$ constraints."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$, and $E$ is the MST edge set.
--   2. $F\subseteq V$ is a (cell) fragment with root $o$, and $E_F$ is the set of edges of $E$ with both endpoints in $F$.
--   3. A weighting $t$ of the edges, supported on $E_F$, is an admissible shortening (constraints (10)) if $0\le t(e)\le w_T(e)$ on $E$ and
--   $$d_t(u,v)\le d(u,v)\ (u,v\in F),\quad d_t(v,o)\le d(v,x)\ (v\in F,\ x\notin F),\quad d_t(v,o)\le\lambda r\ (v\in F).$$
--
--   **Claim.** There are a finite index set $I$ with
--   $$|I|=2|E_F|+|F|^2+2|F|,$$
--   coefficients $a_{i,e}$ for $i\in I$ and $e\in E_F$, and bounds $b_i$ such that, for every $t$ supported on $E_F$,
--   $$t\text{ is admissible}\iff\sum_{e\in E_F}a_{i,e}\,t(e)\le b_i\ \text{ for all }i\in I .$$
--
--   So the optimal fragment shortening is an LP in $|E_F|\le|F|$ variables with $O(|F|^2)$ constraints. For fragments of size $\tilde O(n^{a_0})$, this gives $\tilde O(n^{a_0})$ variables and $\tilde O(n^{2a_0})$ constraints.
--
--   **Formalization Note** The constraints over $x\notin F$ are merged into one per $v$, using $\min_{x\notin F}d(v,x)$. Tree distances are `treeDist E t`, which are linear in $t$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4 (Subquadratic Time), LP for fragment shortenings with constraints (10) (p.42)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_fc.hex_6e.Def_MetricTSPSublinear_IsAdmissibleFragShortening

namespace MetricTSPSublinear

theorem frag_shortening_lp {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n) (lam r : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → {e // e ∈ insideEdges E F} → ℝ) (b : ι → ℝ),
      Fintype.card ι = 2 * (insideEdges E F).card + F.card ^ 2 + 2 * F.card ∧
      ∀ t : Sym2 (Fin n) → ℝ, (∀ e, e ∉ insideEdges E F → t e = 0) →
        (IsAdmissibleFragShortening d E F o lam r t ↔ ∀ i, ∑ e, a i e * t e.1 ≤ b i) := by sorry

end MetricTSPSublinear
