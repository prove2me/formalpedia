-- Prove2me | Theorems.hex_d4.hex_d4.Thm_StudentTeacher976_Adaptivity_advised_selector_from_preterminal_causal_teacher_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_selector_from_preterminal_causal_teacher_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:35:07.282666+00:00
-- url     : https://prove2.me/theorems/d4d48176-0ecb-5877-8717-90abfa7e81b7
-- title:
--   Advised selector extraction needs game contracts only through first passage
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$, and let $r$ and $q$ be polynomial-time resource functions. Suppose a student and a full causal teacher have same-level oracle realizers with length-uniform polynomial advice. Fix any semantic input domain $D$.
--
--   Assume winning against every complete legal reply history on inputs in $D$. At actual rounds where every earlier candidate–reply test failed, require precisely these contracts:
--
--   1. The current student batch contains $q(|x|)$ candidates.
--   2. The teacher returns $q(|x|)$ replies of the presentation's exact refutation width.
--   3. Every current candidate passing its corresponding reply is a valid answer for $R$.
--
--   Then one globally clocked advised selector is correct on $D$:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\;\forall x\in D,\qquad R(x,S(x)).$$
--
--   The domain need not be decidable. Neither candidate counts nor teacher legality and honesty are required after the first passing round. There is no global student-shape or winning assumption outside the specified domain. Teacher efficiency and the contracts through success remain explicit hypotheses, not consequences of presentation faithfulness.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal games; Section3.1 pp20–21 already-won runs and Algorithm1 polynomial-advice simulation stopping at success. Derived advised selector interface with all operational contracts restricted to the completely refuted prefix and its first passing round.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_selector_from_preterminal_causal_teacher_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (f x t (H x t)).length=resource q x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=resource q x.length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) →
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      ∀ j,j<resource q x.length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x∈domain,R x (S x) := by sorry
