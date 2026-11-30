-- Prove2me | Theorems.hex_61.hex_65.Thm_StudentTeacher976_Adaptivity_selected_positive_short_traces_give_advice
-- name    : StudentTeacher976.Adaptivity.selected_positive_short_traces_give_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:40:03.799998+00:00
-- url     : https://prove2.me/theorems/61658c24-8700-5d00-9908-cd7b0b75cf19
-- title:
--   One suitable exact fixed point per length suffices for advised decision
-- statement:
--   Fix a bounded witness presentation $W$ of a language $L$ at level $i$, admissible resources $r,q$, a threshold $N$, and exceptional lists $B_n$ with one polynomial count bound $|B_n|\le p(n)$. Let one fixed polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize the tuple student $f$ globally.
--
--   Assume that one constant $d$ works as follows. For every $n>0$ with $n\ge N$, there exists a positive $k$ for which all the following hold jointly:
--
--   $$
--   k\le(n+1)^d,\qquad k=r(nk);
--   $$
--
--   $f$ has the source shape at size $(n,k,q(nk))$; and every positive $k$-element set $V$ of $n$-bit words avoiding $B_n$ satisfies
--
--   $$
--   \bigl|\operatorname{Trace}_W(f,q(nk),\operatorname{sort}(V);k)\bigr|<k.
--   $$
--
--   Then
--
--   $$
--   L\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   Only one suitable exact fixed point is required at each length; no shape or stopping condition is required at other fixed points. Its choice may depend on the length but not on the individual input. The exceptional lists need no computability or word-length bound. This form matches the source advice proof's choice of one polynomial tuple size for each decision-input length.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, choice of p(n) and the length-by-length good-pair advice construction; AppendixA pp39–40, exact polynomial size conversion. Derived selected-size form retaining polynomial vertex exceptions and finite initial lengths.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.selected_positive_short_traces_give_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (N : ℕ) (B : ℕ→List Word) (p : Polynomial ℕ)
    (hB : ∀n,(B n).length≤p.eval n) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hpoints : ∃ d : ℕ,∀ n : ℕ,0<n → N≤n → ∃ k : ℕ,
      0<k ∧ k≤(n+1)^d ∧ k=r (n*k) ∧
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n ∧ a∉B n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k)) :
    L ∈ DeltaPoly i := by sorry
