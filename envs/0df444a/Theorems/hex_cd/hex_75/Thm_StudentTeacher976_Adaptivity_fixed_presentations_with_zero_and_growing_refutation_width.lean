-- Prove2me | Theorems.hex_cd.hex_75.Thm_StudentTeacher976_Adaptivity_fixed_presentations_with_zero_and_growing_refutation_width
-- name    : StudentTeacher976.Adaptivity.fixed_presentations_with_zero_and_growing_refutation_width
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:27:19.408368+00:00
-- url     : https://prove2.me/theorems/cd752d40-3668-5630-b643-954535f2a28c
-- title:
--   One fixed zero-width/growing-width pair contrasts all uniform game budgets
-- statement:
--   Fix a hierarchy level $i$ and a total, polynomially bounded relation $R$ whose encoded graph belongs to the original deterministic oracle class. Assume explicitly that no uniform original-level selector solves $R$.
--
--   There exist TWO faithful presentations $P,Q$ of this SAME relation, chosen before all resource budgets, such that
--
--   $$c_P=0,\qquad c_Q\text{ is nonconstant},\qquad
--   \forall n\ge0\quad n\le c_Q(n),$$
--
--   with the numerical inequality interpreted under the published natural-coefficient width-polynomial convention. They have contrasting uniform game behavior:
--
--   1. The zero-width presentation $P$ has no shaped uniform winning student at ANY polynomial-time unary round and query functions.
--   2. The SAME presentation $Q$ has a shaped uniform winner in two rounds with one query.
--   3. For EVERY source-admissible pair $r,q$, this SAME $Q$ has a shaped uniform winning student at budgets $r,q$.
--
--   Only the students may depend on the resource functions. Neither presentation is chosen anew for a budget. All claims include the empty raw input and use the published length-one resource convention.
--
--   This strengthens the fixed-presentation resource-gap interface with explicit width information. It is not a separation of underlying-relation classes: the same $R$ belongs to every admissible class through $Q$. The absence of a uniform selector is an explicit premise, not inferred from the decision-hardness hypothesis.
--
--   **Formalization Note.** The bound on $c_Q$ uses natural coefficients of the exact width polynomial and is not asserted for other classes of integer-valued length functions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7 and §3.1 pp.19–21: total verifiable tasks, refutable presentations and resource-sensitive uniform games. Derived strengthening of the fixed-presentation gap, using two-round certified refinement, same-presentation resource embedding and the uniform width obstruction. This is explicitly a presentation comparison, not Theorem 1.4.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.fixed_presentations_with_zero_and_growing_refutation_width (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (htotal : ∀ x,∃ y,R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length≤b.eval x.length)
    (hhard : ¬∃ S : Word→Word,InFP i S ∧ ∀ x,R x (S x)) :
    ∃ P Q : RefutablePresentation i R,
      P.refutationLength=0 ∧
      (¬∃ c : ℕ,Q.refutationLength=Polynomial.C c) ∧
      (∀ n,n≤Q.refutationLength.eval n) ∧
      (∀ r q : ℕ→ℕ,PolyTimeLength r → PolyTimeLength q →
        ¬∃ f : Student,UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f) ∧
      (∃ f : Student,UniformStudent i f ∧ StudentShape Q (fun _ => 2) (fun _ => 1) f ∧
        StudentWins Q (fun _ => 2) (fun _ => 1) f) ∧
      ∀ r q : ℕ→ℕ,AdmissibleRounds r → AdmissibleQueries q →
        ∃ f : Student,UniformStudent i f ∧ StudentShape Q r q f ∧ StudentWins Q r q f := by sorry
