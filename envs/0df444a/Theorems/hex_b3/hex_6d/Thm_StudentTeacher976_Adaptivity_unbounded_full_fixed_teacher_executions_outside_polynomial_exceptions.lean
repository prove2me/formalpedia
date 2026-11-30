-- Prove2me | Theorems.hex_b3.hex_6d.Thm_StudentTeacher976_Adaptivity_unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions
-- name    : StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:37:01.030134+00:00
-- url     : https://prove2.me/theorems/b36d6efe-cf2d-54e1-b98a-d1df723e33c3
-- title:
--   Full teacher executions avoid every polynomial exceptional input set
-- statement:
--   Assume $\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}$ and fix an admissible round function $r$. There is a language $L\in\Sigma_{i+1}^p$ with a bounded witness presentation $W$ that works simultaneously for every admissible query function $q$.
--
--   Let one polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize a tuple student $f$ of the prescribed shape at all positive exact fixed points. Choose arbitrary exceptional lists $B_n$ with one polynomial count bound $|B_n|\le p(n)$. For every threshold $N$, there exist positive $n,k$ and a $k$-element set $V$ such that
--
--   $$
--   n\ge N,\qquad k=r(nk),\qquad
--   \forall a\in V:\ |a|=n,\ a\in L,\ a\notin B_n,
--   $$
--
--   and
--
--   $$
--   \bigl|\operatorname{Trace}_W(f,q(nk),\operatorname{sort}(V);k)\bigr|=k.
--   $$
--
--   No winning premise is imposed on $f$. The exceptional lists need no computability or word-length bound. The language and witness presentation are chosen before the query function, student and exceptional lists. This strengthens the source fixed-teacher obstruction: polynomially many exceptional vertices per length cannot contain a vertex of every sufficiently large full-budget execution.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, fixed teacher, positive-set covering, polynomial residual and advice contradiction; AppendixA pp39–40, exact size conversion. Derived robustness strengthening by applying the same advice contradiction after removing polynomial-count exceptional vertices.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f) →
      ∀(B : ℕ→List Word)(p : Polynomial ℕ),(∀n,(B n).length≤p.eval n) →
      ∀N : ℕ,∃(n k : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ 0<k ∧ k=r (n*k) ∧
        (∀a∈V,a∈positiveInputs W n ∧ a∉B n) ∧ V.card=k ∧
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length=k := by sorry
