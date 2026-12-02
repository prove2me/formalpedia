-- Prove2me | Theorems.hex_9e.hex_24.Thm_StudentTeacher976_Adaptivity_uniform_selectors_win_every_presentation_at_positive_budgets
-- name    : StudentTeacher976.Adaptivity.uniform_selectors_win_every_presentation_at_positive_budgets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:39:21.754049+00:00
-- url     : https://prove2.me/theorems/9e24b169-b14b-5fb1-8ab5-98bd90657780
-- title:
--   Uniform selectors win every faithful presentation at all positive budgets
-- statement:
--   Fix a hierarchy level $i$, a total refutable relation $R$, and ANY faithful level-$i$ presentation $P$ of $R$. Suppose a uniform selector already computes a correct answer:
--
--   $$S\in\mathrm{FP}^{\Sigma_i^p},\qquad\forall x\quad R(x,S(x)).$$
--
--   Let $r,q$ be polynomial-time unary resource functions whose effective round and query budgets are positive on every input, including the length-one convention for the empty input. Then this SAME presentation has a uniform winning student:
--
--   $$\exists g\quad
--   \operatorname{UniformStudent}_i(g)\ \land\
--   \operatorname{StudentShape}(P,r,q,g)\ \land\
--   \operatorname{StudentWins}(P,r,q,g).$$
--
--   The student has one globally clocked uniform oracle program at the selector's original level, exact query counts, one polynomial candidate bound on all legal prefixes, and empty output at or after the round budget. Its first query is the selector's valid answer. No monotonicity or unboundedness of either resource function is assumed.
--
--   This makes explicit that a relation with a uniform selector is easy for every faithful refutation presentation and every positive polynomial-time resource budget. The selector is an explicit hypothesis; no efficient teacher or translation between presentations is inferred.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7: genuine answers satisfy the predicate against every legal refutation, and students may output uniform polynomial-time answers. Derived selector-to-game interface with exact shape and positive polynomial-time budgets.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selectors_win_every_presentation_at_positive_budgets (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (S : Word→Word) (hS : InFP i S) (hcorrect : ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n,1≤resource r n) (hqpos : ∀ n,1≤resource q n) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧ StudentWins P r q g := by sorry
