-- Prove2me | Theorems.hex_d6.hex_62.Thm_StudentTeacher976_Adaptivity_uniform_deficit_sensitive_advice_decision
-- name    : StudentTeacher976.Adaptivity.uniform_deficit_sensitive_advice_decision
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:29:15.195408+00:00
-- url     : https://prove2.me/theorems/d66272d1-919c-5246-8829-c31a386916ca
-- title:
--   Uniform advice decisions with a teacher-deficit table bound
-- statement:
--   Fix a level $i$, a language $L$ with witness presentation $W$, a polynomial-time query function $q$, and one uniform advised tuple student $f$. There is one advised oracle algorithm $F$, chosen before the input length or the deficit, that is sound on every input and every supplied table word.
--
--   For any length $n$ and integers $k,d$ with $k>0$, $q(\max(1,nk))>0$, and $1\le d\le k$, assume $f$ has the published tuple shape at that size and every $k$-element set $V$ of positive $n$-bit instances has a fixed-teacher trace satisfying
--
--   $$|\operatorname{trace}(V)|+d\le k.$$
--
--   Write $b_W(n)$ for the witness length and put
--
--   $$T=\left(\left\lfloor\frac{k-d}{d}\right\rfloor+1\right)(n+1).$$
--
--   There is a table word $a$ such that
--
--   $$|a|\le20(T+1)(k+1)(n+b_W(n)+10),$$
--
--   and, for every $n$-bit word $x$,
--
--   $$F(x,a)\text{ accepts}\quad\Longleftrightarrow\quad x\in L.$$
--
--   The explicit bound measures the additional serialized cover-and-witness table. The algorithm may inherit polynomial advice from the given student; that advice is separately accounted for by the advised computation model. The table includes the residual positive instances, so correctness holds on every input of the selected length. No universal winning hypothesis is imposed; the trace-shortness condition concerns the actual fixed teacher.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21: good-pair covering sets, Q=union(S_j) union residual, least-witness advice, Algorithm1. Quantitative extension carrying a uniform deficit d in actual teacher traces through the covering count and explicit serialized witness-table bound. Unit deficit recovers the source O(n*k^2) word-count regime with polynomial witness-length encoding.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.uniform_deficit_sensitive_advice_decision (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    ∃ F : Word → Word, InFPAdvice i F ∧
      (∀ x a : Word, (F (tup [x,a])).headD false = true → x ∈ L) ∧
      ∀ n k d : ℕ, 0 < k → 0 < resource q (n*k) → 0 < d → d ≤ k →
        TupleStudentShape W n k (resource q (n*k)) f →
        (∀ V : Finset Word, (∀ a ∈ V, a ∈ positiveInputs W n) → V.card = k →
          (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length+d ≤ k) →
        ∃ a : Word,
          a.length ≤ 20*((((k-d)/d+1)*(n+1))+1)*(k+1)*(n+W.length.eval n+10) ∧
          ∀ x : Word, x.length = n → ((F (tup [x,a])).headD false = true ↔ x ∈ L) := by sorry
