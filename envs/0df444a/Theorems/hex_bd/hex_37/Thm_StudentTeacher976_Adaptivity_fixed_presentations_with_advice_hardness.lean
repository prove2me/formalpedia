-- Prove2me | Theorems.hex_bd.hex_37.Thm_StudentTeacher976_Adaptivity_fixed_presentations_with_advice_hardness
-- name    : StudentTeacher976.Adaptivity.fixed_presentations_with_advice_hardness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:56:06.763612+00:00
-- url     : https://prove2.me/theorems/bd375ef5-876e-5831-93b3-ddd65da21fdb
-- title:
--   A fixed pair with advice-hard and uniformly easy refutation interfaces
-- statement:
--   Let $R$ be a total polynomially bounded search relation with a $\Delta_{i+1}^p$ graph. Suppose no function in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ selects a valid answer on every input, where one polynomially bounded advice word is shared by all inputs of each length.
--
--   There is one pair of faithful refutable presentations $P,Q$ of the same $R$, chosen before all resource budgets, such that:
--
--   1. At every pair of polynomial-time unary length budgets $r,q$, $P$ has no winning student with a global polynomial-time oracle realizer and polynomial advice.
--   2. $Q$ has an ordinary uniform winning student in two rounds with one query per round.
--   3. The same $Q$ has an ordinary uniform winning student at every source-admissible pair $r,q$.
--
--   Thus the distinction is already present between advised solvability of one interface and uniform solvability of the other:
--
--   $$
--   \exists P,Q\;\bigl[\forall r,q\in\mathrm{polytime},\ P\text{ has no advised winning student}\bigr],
--   $$
--
--   while $Q$ has the stated uniform students. Neither presentation varies with the resource functions. No decision-hardness assumption is used beyond the explicit absence of an advised selector for this relation.
--
--   This comparison clarifies the advice version of the presentation-transfer obligation associated with Definitions1.1–1.2 and Algorithm1's nonuniform construction. It supplies no separation of underlying-relation classes: the same relation belongs to the two-round and every admissible class through $Q$.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and §3.1 pp19–21, especially the global polynomial-advice interface in Algorithm1. Derived advised presentation comparison, using the verified uniform resource comparison and advised honest-teacher simulation; not a numbered assertion of the source or a replacement for its main class-separation target.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.fixed_presentations_with_advice_hardness (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y, s = tup [x,y] ∧ R x y} ∈ Delta i)
    (htotal : ∀ x, ∃ y, R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y, R x y → y.length ≤ b.eval x.length)
    (hhard : ¬ ∃ F : Word → Word, InFPAdvice i F ∧ ∀ x, R x (F x)) :
    ∃ P Q : RefutablePresentation i R,
      (∀ r q : ℕ → ℕ, PolyTimeLength r → PolyTimeLength q →
        ¬ ∃ f : Student,
          (∃ F : Word → Word, InFPAdvice i F ∧
            ∀ (x : Word) (t : ℕ) (H : List (List Word)),
              F (tup [x,List.replicate (t+1) true,tup (H.map tup)]) = tup (f x t H)) ∧
          StudentShape P r q f ∧ StudentWins P r q f) ∧
      (∃ g : Student, UniformStudent i g ∧ StudentShape Q (fun _ => 2) (fun _ => 1) g ∧
        StudentWins Q (fun _ => 2) (fun _ => 1) g) ∧
      ∀ r q : ℕ → ℕ, AdmissibleRounds r → AdmissibleQueries q →
        ∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g := by sorry
