-- Prove2me | Theorems.hex_a2.hex_53.Thm_StudentTeacher976_Adaptivity_history_bounded_existential_closure
-- name    : StudentTeacher976.Adaptivity.history_bounded_existential_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:44:54.655687+00:00
-- url     : https://prove2.me/theorems/a25332c1-750b-5c00-b06b-1a983459c50c
-- title:
--   Bounded existential quantification over legal histories
-- statement:
--   Fix a hierarchy level $i$, polynomial-time round and query functions $r,q$, and a polynomial reply width $c$. Let $V(x,h)$ be any predicate whose pair-encoding language is in $\Delta_{i+1}^p$. For an input of length $n$, write $r^*(n)=r(\max(1,n))$ and $q^*(n)=q(\max(1,n))$.
--
--   Existential quantification over complete legal histories preserves the next existential hierarchy level:
--
--   $$
--   \{x:\exists H\in(\{0,1\}^{c(|x|)})^{r^*(|x|)\times q^*(|x|)},\quad
--   V(x,\langle H\rangle)\}\in\Sigma_{i+1}^p.
--   $$
--
--   The history is encoded as a tuple of encoded reply batches. Its budgets are evaluated at the original length $|x|$. Encoding changes only the verifier's structured input and the polynomial certificate bound. Empty inputs, zero-width replies and zero resource values are included.
--
--   No student, teacher, winning condition or total search relation is needed. This structured certificate closure can be reused for any efficiently checkable property of legal histories, including the fully refuted-run predicate.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 polynomially bounded legal histories and causal game verification; Section3.1 pp20–21 run simulation. Derived general bounded-history certificate closure. Existential hierarchy closure follows Arora–Barak, Computational Complexity, web draft https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4, printed p93 (PDF p5).

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.history_bounded_existential_closure (i : ℕ) (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (c : Polynomial ℕ) (V : Word → Word → Prop)
    (hV : {s | ∃ x y,s=tup [x,y] ∧ V x y}∈Delta i) :
    {x : Word | ∃ H : List (List Word),
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      V x (tup (H.map tup))}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
