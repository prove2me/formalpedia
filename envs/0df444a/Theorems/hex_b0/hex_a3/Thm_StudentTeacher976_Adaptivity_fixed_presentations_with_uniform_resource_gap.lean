-- Prove2me | Theorems.hex_b0.hex_a3.Thm_StudentTeacher976_Adaptivity_fixed_presentations_with_uniform_resource_gap
-- name    : StudentTeacher976.Adaptivity.fixed_presentations_with_uniform_resource_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:57:25.031583+00:00
-- url     : https://prove2.me/theorems/b0a3cbab-bef0-5e32-bc51-2f233d8ed10c
-- title:
--   A fixed pair of presentations contrasting all polynomial resource budgets
-- statement:
--   Let $i\ge0$, and let $R(x,y)$ be a total search relation whose graph is in $\Delta_{i+1}^p$. Suppose a polynomial $b$ bounds every valid answer by $|y|\le b(|x|)$, and suppose no single function in $\mathrm{FP}^{\Sigma_i^p}$ selects a valid answer on every input.
--
--   There are two faithful refutable presentations $P,Q$ of this same relation, chosen once before all resource functions, with the following properties:
--
--   1. For every pair of polynomial-time unary length functions $r,q$, no uniform student of the prescribed shape wins the $P$ game at resources $(r,q)$.
--   2. The $Q$ game has a uniform winning student using two rounds and one query per round.
--   3. For every source-admissible pair $r,q$, the same $Q$ game has a uniform winning student at resources $(r,q)$.
--
--   In particular, the quantifier order is
--
--   $$
--   \exists P,Q\;\bigl[(\forall r,q\in\mathrm{polytime})\;\text{no winning student for }P\bigr]
--   \quad\text{and}\quad
--   (\forall r,q\text{ admissible})\;\text{a winning student for }Q.
--   $$
--
--   The two presentations retain exactly the same underlying valid answers. Only their refutation interfaces differ. This comparison sharpens the presentation-invariance obstruction associated with Definitions 1.1–1.2: the underlying relation itself belongs to the two-round class and to every admissible resource class. It is not a separation of those underlying relation classes.
--
--   **Formalization Note** The first assertion does not require positivity, monotonicity or growth of $r,q$. Resources on the empty input retain the mission's length-one convention. The final assertion uses the same presentation $Q$ and may choose a different student for each resource pair.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and §3.1 p19 coordinate-and-witness refutations. Derived presentation comparison using the verified total-certified-refinement and eventual-resource-embedding lemmas; not asserted as a numbered theorem of the source and not a proof of its class separation.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.fixed_presentations_with_uniform_resource_gap (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y, s = tup [x,y] ∧ R x y} ∈ Delta i)
    (htotal : ∀ x, ∃ y, R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y, R x y → y.length ≤ b.eval x.length)
    (hhard : ¬ ∃ F : Word → Word, InFP i F ∧ ∀ x, R x (F x)) :
    ∃ P Q : RefutablePresentation i R,
      (∀ r q : ℕ → ℕ, PolyTimeLength r → PolyTimeLength q →
        ¬ ∃ f : Student, UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f) ∧
      (∃ g : Student, UniformStudent i g ∧ StudentShape Q (fun _ => 2) (fun _ => 1) g ∧
        StudentWins Q (fun _ => 2) (fun _ => 1) g) ∧
      ∀ r q : ℕ → ℕ, AdmissibleRounds r → AdmissibleQueries q →
        ∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g := by sorry
