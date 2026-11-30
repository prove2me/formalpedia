-- Prove2me | Theorems.hex_c8.hex_3f.Thm_StudentTeacher976_Adaptivity_advised_causal_teachers_have_superpolynomial_refutation_or_honesty_failures
-- name    : StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_refutation_or_honesty_failures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:25:02.342425+00:00
-- url     : https://prove2.me/theorems/c83fd1b4-9b37-51c7-9836-42f3bc89ee0e
-- title:
--   Superpolynomial failures of refutation legality or first-passage honesty
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$, and assume $R$ has no advised same-level selector. Fix polynomial-time resource functions, an advised globally shaped winning student, and a causal teacher with an advised same-level oracle realizer.
--
--   Call an input good when these two actual-run laws hold:
--
--   1. The teacher supplies one exact-width reply per current candidate in every round where all tests through that round failed.
--   2. Every current candidate passing its indexed reply is a valid $R$-answer whenever all earlier tests failed.
--
--   For every polynomial $p$ and threshold $N$, there is a positive length $n\ge N$ and a finite set $V$ of distinct $n$-bit inputs such that
--
--   $$|V|>p(n),\qquad\forall x\in V,\quad x\text{ is not good}.$$
--
--   Thus these inputs have a legality failure in a fully refuted round or a same-candidate honesty failure at first passage. A shape violation confined to an otherwise successful final response does not count. Neither an efficient teacher nor advised selector hardness is inferred from presentation faithfulness; the no-advised-selector premise is explicit.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 bounded total relations and winning games; Section3.1 pp20–21 terminal handling and Algorithm1 advice simulation. Derived quantitative obstruction distinguishing legality on genuinely refuted rounds from indexed honesty at first passage, combined with polynomial-advice repair of sparse search errors.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_refutation_or_honesty_failures (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ Good x) ∧ p.eval n<V.card := by sorry
