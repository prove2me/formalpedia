-- Prove2me | Theorems.hex_82.hex_40.Thm_StudentTeacher976_Adaptivity_uniform_selector_games_iff_effective_budgets_positive
-- name    : StudentTeacher976.Adaptivity.uniform_selector_games_iff_effective_budgets_positive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:55:48.372435+00:00
-- url     : https://prove2.me/theorems/82402d66-b123-5585-be00-9e2d1826ac87
-- title:
--   Selector-solvable games exist exactly at positive effective budgets
-- statement:
--   Fix a hierarchy level $i$, a faithful level-$i$ presentation $P$ of a relation $R$, and an explicitly supplied uniform selector
--
--   $$S\in\mathrm{FP}^{\Sigma_i^p},\qquad\forall x\quad R(x,S(x)).$$
--
--   Let $r,q$ be polynomial-time unary round and query functions. A uniform shaped winning student for this same presentation and these budgets exists if and only if both effective budgets are positive at every raw input length:
--
--   $$\begin{aligned}
--   &\exists g\quad\operatorname{UniformStudent}_i(g)\ \land\
--   \operatorname{StudentShape}(P,r,q,g)\ \land\
--   \operatorname{StudentWins}(P,r,q,g)\\
--   &\hspace{2em}\Longleftrightarrow\quad
--   \forall n\ge0\quad 1\le r(\max\{1,n\})\ \land\ 1\le q(\max\{1,n\}).
--   \end{aligned}$$
--
--   No monotonicity or unboundedness assumption is imposed. The positivity requirement at the empty raw input is precisely the length-one resource convention; no condition on $r(0)$ or $q(0)$ is inferred.
--
--   Necessity follows from the winning condition alone, independently of uniformity or student shape: complete legal histories exist even when a budget is zero. Sufficiency uses the given selector and same-presentation resource embedding. This identifies the exact zero-budget boundary for selector-solvable relations without supplying a selector for an arbitrary relation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7: a winning complete legal history must contain a permitted round and query. Derived exact boundary characterization in the explicit uniform-selector case, retaining the published empty-input convention.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_games_iff_effective_budgets_positive (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (S : Word→Word) (hS : InFP i S) (hcorrect : ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) :
    (∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧ StudentWins P r q g) ↔
      ∀ n,1≤resource r n ∧ 1≤resource q n := by sorry
