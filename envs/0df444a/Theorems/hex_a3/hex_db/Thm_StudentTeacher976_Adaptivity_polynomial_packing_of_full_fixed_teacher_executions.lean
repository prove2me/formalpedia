-- Prove2me | Theorems.hex_a3.hex_db.Thm_StudentTeacher976_Adaptivity_polynomial_packing_of_full_fixed_teacher_executions
-- name    : StudentTeacher976.Adaptivity.polynomial_packing_of_full_fixed_teacher_executions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:52:07.034331+00:00
-- url     : https://prove2.me/theorems/a3dbc316-2437-5380-92e4-87f594d04d8e
-- title:
--   Polynomially large disjoint families of full fixed-teacher executions
-- statement:
--   Assume $\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}$ and fix an admissible round function $r$. There is a language $L\in\Sigma_{i+1}^p$ with a bounded witness presentation $W$ having the following property.
--
--   Choose any size sequence and constant satisfying, for every positive length,
--
--   $$
--   1\le\kappa(n)\le(n+1)^d,\qquad\kappa(n)=r(n\kappa(n)).
--   $$
--
--   Choose any admissible query function $q$ and a tuple student $f$ realized by one polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program, with the source shape at these selected sizes. For every polynomial $A\in\mathbb N[X]$ and threshold $N$, there is a positive $n\ge N$ and a finite family $\mathcal F$ of pairwise disjoint sets of positive $n$-bit inputs such that
--
--   $$
--   |\mathcal F|\ge A(n),\qquad |V|=\kappa(n)\quad(V\in\mathcal F),
--   $$
--
--   and every member gives a full-budget actual fixed-teacher execution:
--
--   $$
--   \bigl|\operatorname{Trace}_W(f,q(n\kappa(n)),\operatorname{sort}(V);\kappa(n))\bigr|=\kappa(n)
--   \quad(V\in\mathcal F).
--   $$
--
--   The language and witness presentation precede all other choices. The student has no winning premise, and the size sequence need not be computable. This is a packing strengthening of the source fixed-teacher obstruction: the failures at arbitrarily large lengths admit disjoint input families exceeding any prescribed polynomial count.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, positive sets, fixed teacher, polynomial residual and advice contradiction; AppendixA pp39–40, exact size conversion. Derived packing strengthening of the source obstruction using maximal-packing union bounds. Reuses the verified platform theorem HSElemKernel.packing_eq_1 (b964cb12-790a-48ac-a683-e9ed1bf0c78e), Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set, arXiv:2609.06512, held version Section2.2 pp3–4, maximal packing and Eq(1).

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Data.Finset.Pairwise
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.polynomial_packing_of_full_fixed_teacher_executions (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(κ : ℕ→ℕ)(d : ℕ),
      (∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n)) →
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀(A : Polynomial ℕ)(N : ℕ),∃(n : ℕ)(F : Finset (Finset Word)),
        0<n ∧ N≤n ∧ (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀V∈F,(∀a∈V,a∈positiveInputs W n) ∧ V.card=κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n) ∧
        A.eval n≤F.card := by sorry
