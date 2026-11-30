-- Prove2me | Theorems.hex_d5.hex_4c.Thm_StudentTeacher976_Adaptivity_eventual_positive_short_traces_give_advice
-- name    : StudentTeacher976.Adaptivity.eventual_positive_short_traces_give_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:26:18.887713+00:00
-- url     : https://prove2.me/theorems/d54cc73e-b632-5ec9-bd36-206387f9db94
-- title:
--   Eventual short positive executions suffice for advised decision
-- statement:
--   Let $W$ present a language $L$ by bounded witnesses at hierarchy level $i$. Let $r,q$ be admissible resources, fix a threshold $N$, and let one polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize a tuple student $f$ globally.
--
--   For positive lengths $n\ge N$ and positive $k=r(nk)$, assume the source shape condition and short actual fixed-teacher runs on every $k$-element set $V$ of positive $n$-bit words:
--
--   $$
--   \bigl|\operatorname{Trace}_W(f,q(nk),\operatorname{sort}(V);k)\bigr|<k.
--   $$
--
--   Only beyond the same threshold, assume exact polynomially bounded fixed points: for one constant $d$ and every $n>0$ with $n\ge N$, some $k$ satisfies
--
--   $$
--   1\le k\le(n+1)^d,\qquad k=r(nk).
--   $$
--
--   Then
--
--   $$
--   L\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   No student shape, stopping condition, or fixed point is required below the threshold. The advised realization of $f$ is one fixed program, and all larger-length executions use the canonical normalized witness-tuple teacher. This asymptotic form makes the finite-length exception handling in the source's advice argument explicit.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, good-pair advice construction and Algorithm1 for each input length; AppendixA pp39–40, polynomial size conversion. Derived asymptotic form of the source advice implication, with the finite exceptional lengths explicitly handled by polynomial advice.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.eventual_positive_short_traces_give_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (N : ℕ) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ,0<n → N≤n → 0<k → k=resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → N≤n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by sorry
