-- Prove2me | Theorems.hex_d5.hex_ac.Thm_StudentTeacher976_Adaptivity_advice_refutation_translation_transfer
-- name    : StudentTeacher976.Adaptivity.advice_refutation_translation_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:40:57.83305+00:00
-- url     : https://prove2.me/theorems/d5aceca6-1a0d-54ad-aa3a-2b04e82f171b
-- title:
--   Causal refutation transfer with polynomial advice
-- statement:
--   Let $P,Q$ be refutable presentations of one relation at hierarchy level $i$. Let $q$ be a polynomial-time unary query-count function and let $r$ be any round-count function. Suppose one globally advised oracle computation translates each legal $P$ refutation $z$ for $(x,y)$ into a $Q$ refutation $\psi(x,y,z)$ of exactly the prescribed width, and
--
--   $$
--   Q(x,y,\psi(x,y,z))\Longrightarrow P(x,y,z)
--   $$
--
--   for every legal-width $z$. Here the symbols $P,Q$ in the formula denote their efficient tests.
--
--   Every uniform winning student for $Q$ at resources $(r,q)$ then yields a student for $P$ at the same resources, with one global polynomial-time oracle realizer and polynomial advice. The resulting student has the prescribed candidate shape and wins against every complete legal reply history.
--
--   The translator's realizer is fixed before all $(x,y,z)$; the student's realizer is fixed before all inputs, rounds and histories. Advice is bounded by one polynomial and shared by all raw arguments of each length. Current teacher replies are never supplied to current student calls.
--
--   This is the causal composition principle for the games of Definition1.2, extended to the polynomial-advice computations used in Algorithm1. It assumes the translator explicitly. Equality of the underlying relation alone supplies neither this translator nor its complexity bound. No positivity, monotonicity, unboundedness or computability premise on $r$ is required by the transfer.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal simultaneous-query games and §3.1 p21 Algorithm1 polynomial-advice computation. Derived causal composition interface under an explicitly supplied efficient refutation translator; advice extension of the uniform refutation-transfer component.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advice_refutation_translation_transfer {i : ℕ} {R : SearchRelation}
    (P Q : RefutablePresentation i R) (r q : ℕ → ℕ) (hq : PolyTimeLength q)
    (ψ : Word → Word → Word → Word)
    (heff : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ x y z, F (tup [x,y,z]) = ψ x y z)
    (hlen : ∀ x y z : Word, z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (htest : ∀ x y z : Word, z.length=P.refutationLength.eval x.length →
      Q.test x y (ψ x y z) → P.test x y z)
    (g : Student) (hg : UniformStudent i g)
    (hshape : StudentShape Q r q g) (hwin : StudentWins Q r q g) :
    ∃ f : Student,
      (∃ F : Word → Word, InFPAdvice i F ∧
        ∀ (x : Word) (t : ℕ) (H : List (List Word)),
          F (tup [x,List.replicate (t+1) true,tup (H.map tup)]) = tup (f x t H)) ∧
      StudentShape P r q f ∧ StudentWins P r q f := by sorry
