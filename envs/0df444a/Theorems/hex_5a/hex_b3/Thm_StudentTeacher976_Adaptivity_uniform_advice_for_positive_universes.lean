-- Prove2me | Theorems.hex_5a.hex_b3.Thm_StudentTeacher976_Adaptivity_uniform_advice_for_positive_universes
-- name    : StudentTeacher976.Adaptivity.uniform_advice_for_positive_universes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:54:54.076722+00:00
-- url     : https://prove2.me/theorems/5ab3a6e6-8d97-5281-9b30-ca006d0e5387
-- title:
--   Uniform advice on positive universes from fractional teacher deficits
-- statement:
--   Fix a hierarchy level $i$, a witness presentation $W$ of a language $L$, a polynomial-time query function $q$, and an advised uniform tuple student $f$. There is one advised oracle algorithm $F$, chosen before all size parameters and positive universes, such that acceptance on any word with any supplied table implies membership in $L$.
--
--   Consider a length $n$, positive width $k$ and query count $q(\max(1,nk))$, integers $s,d>0$ with $d\le sk$, a threshold $b\ge k-1$, and the published student shape at this size. Let $U$ be any finite set of positive $n$-bit words. Suppose every $V\subseteq U$ with $|V|>b$ satisfies
--
--   $$\binom{|V|}k d\le s\sum_{\substack{T\subseteq V\\|T|=k}}(k-|\operatorname{trace}(T)|).$$
--
--   Put
--
--   $$T_0=\left(\left\lfloor\frac{sk-d}{d}\right\rfloor+1\right)(n+1).$$
--
--   There is an additional table word $a$ such that
--
--   $$|a|\le20(T_0+1)(\max(k,b)+1)(n+b_W(n)+10),$$
--
--   and
--
--   $$\forall x\in U:\ F(x,a)\text{ accepts}.$$
--
--   The table includes the bounded residual dictionary. The displayed bound covers the added table; advice inherited from the student remains separately accounted for. Completeness is asserted on the chosen positive universe, while soundness holds globally. Taking $U$ to contain all positive words of the length yields exact decisions at that length.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, finite positive universe U, good-pair covering sets, residual dictionary and Algorithm1. Generalized uniform recognition on arbitrary positive universes under scaled induced-set average deficits, preserving exact actual tuple width k.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.uniform_advice_for_positive_universes (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    ∃ F : Word → Word, InFPAdvice i F ∧
      (∀ x a : Word, (F (tup [x,a])).headD false = true → x ∈ L) ∧
      ∀ n k d s b : ℕ, 0 < k → 0 < resource q (n*k) → 0 < d → d ≤ s*k → 0 < s → k-1 ≤ b →
        TupleStudentShape W n k (resource q (n*k)) f →
        ∀ U : Finset Word, (∀ x ∈ U, x ∈ positiveInputs W n) →
        (∀ V ⊆ U, b < V.card →
          V.card.choose k*d ≤ s * (∑ T ∈ V.powersetCard k,
            (k-(fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length))) →
        ∃ a : Word,
          a.length ≤ 20*((((s*k-d)/d+1)*(n+1))+1)*(max k b+1)*(n+W.length.eval n+10) ∧
          ∀ x ∈ U, (F (tup [x,a])).headD false = true := by sorry
