-- Prove2me | Theorems.hex_c0.hex_59.Thm_StudentTeacher976_Adaptivity_advice_reachable_teacher_selector_on_domain
-- name    : StudentTeacher976.Adaptivity.advice_reachable_teacher_selector_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:12:07.339756+00:00
-- url     : https://prove2.me/theorems/c0595faf-8700-5e71-a5e7-a295d9acabaa
-- title:
--   Advised actual-run witnessing on a semantic input domain
-- statement:
--   Let $R$ be a total refutable search relation with presentation $P$ at hierarchy level $i$, and let $r,q$ be polynomial-time length functions. Fix an arbitrary set $D$ of input words. A student and a batch teacher are each implemented by one polynomial-time oracle program with polynomial advice. Let $H(x,t)$ be their actual causal history, starting empty and appending the teacher's reply to the current candidate batch at each round.
--
--   For each $x\in D$, suppose:
--
--   1. The student wins against every legal complete history for that input.
--   2. On the actual run before the round budget expires, the student makes exactly $q$ queries and the teacher returns exactly $q$ replies, each of the presentation's exact prescribed width.
--   3. Every current candidate passing its corresponding actual teacher reply is an $R$-answer.
--
--   Then one globally total advised oracle function $F$ satisfies
--
--   $$
--   \forall x\in D,\qquad R(x,F(x)).
--   $$
--
--   The advice and polynomial clock of $F$ are chosen before all inputs and depend only on the original input length. The set $D$ need not be decidable; no test for membership in $D$ is assumed. No promise of legal replies, correct answers or winning behavior is imposed outside $D$.
--
--   This operational witnessing theorem formalizes a promise-domain version of the source's simulation in Algorithm1. It extends the full-domain actual-run selector while keeping the distinction between a computable simulation teacher and the unrestricted teachers quantified in the definition of winning. It does not imply a separation of relation classes.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p21 Algorithm1 and its witness-simulation correctness argument; Definition1.2 p7 for causal students and universal-history winning. Derived semantic-domain operational generalization of the published full-domain actual-run witnessing lemma, not an extra assumption in the main separation.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.advice_reachable_teacher_selector_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (D : Set Word) (f : Student)
    (hf : ∃ G : Word → Word, AdviceComputations.InFPAdvice i G ∧
      ∀ x t H, G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hwin : ∀ x ∈ D, ∀ K, HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t, t < resource r x.length ∧ ∃ j, j < resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j []))
    (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word, AdviceComputations.InFPAdvice i T ∧
      ∀ x C, T (tup [x,tup C]) = tup (teacher x C))
    (H : Word → ℕ → List (List Word))
    (hH0 : ∀ x, H x 0 = [])
    (hHsucc : ∀ x t, H x (t+1) = H x t ++ [teacher x (f x t (H x t))])
    (hqueries : ∀ x ∈ D, ∀ t, t < resource r x.length →
      (f x t (H x t)).length = resource q x.length)
    (hwidth : ∀ x ∈ D, ∀ t, t < resource r x.length →
      (teacher x (f x t (H x t))).length = resource q x.length ∧
      ∀ z ∈ teacher x (f x t (H x t)), z.length = P.refutationLength.eval x.length)
    (hsound : ∀ x ∈ D, ∀ t, t < resource r x.length → ∀ j, j < resource q x.length →
      P.test x ((f x t (H x t)).getD j [])
        ((teacher x (f x t (H x t))).getD j []) →
      R x ((f x t (H x t)).getD j [])) :
    ∃ F : Word → Word, AdviceComputations.InFPAdvice i F ∧ ∀ x ∈ D, R x (F x) := by sorry
