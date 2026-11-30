-- Prove2me | Theorems.hex_8a.hex_f1.Thm_StudentTeacher976_Adaptivity_advised_selector_with_legality_only_on_refuted_rounds
-- name    : StudentTeacher976.Adaptivity.advised_selector_with_legality_only_on_refuted_rounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:15:24.649859+00:00
-- url     : https://prove2.me/theorems/8af1fb49-c953-5dff-9b18-f09a8fdd9c7c
-- title:
--   Advised selectors need legal replies only in fully refuted rounds
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$, with polynomial-time resource functions. Suppose a student and a full causal teacher have same-level oracle realizers with length-uniform polynomial advice. Fix any semantic input domain $D$, and assume winning against every complete legal history on $D$.
--
--   Require the prescribed actual candidate count whenever all earlier query tests failed. Require the prescribed teacher reply count and exact certificate widths only when every query test through the current round failed. Require same-candidate honesty when all earlier tests failed: each current candidate passing its indexed reply is a valid $R$-answer.
--
--   Then one globally clocked advised selector is correct on $D$:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\;\forall x\in D,\qquad R(x,S(x)).$$
--
--   No shape condition is needed for the first passing response. The candidate-count and honesty conditions still apply at that round. Membership in $D$ need not be decidable, and no global shape or winning hypothesis outside $D$ is imposed. The efficient teacher and honesty law are explicit premises.
--
--   **Formalization Note** A missing entry of the successful response uses the indexed empty-word default, which is included in the honesty premise.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal games; Section3.1 pp20–21 terminal handling and Algorithm1 polynomial-advice simulation. Derived advised selector interface with legal replies required only on fully refuted rounds and candidate counts and honesty required through first passage, retaining the published total indexed-reply convention.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_selector_with_legality_only_on_refuted_rounds (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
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
      (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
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
