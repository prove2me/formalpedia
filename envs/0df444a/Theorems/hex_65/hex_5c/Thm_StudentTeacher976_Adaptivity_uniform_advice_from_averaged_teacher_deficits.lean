-- Prove2me | Theorems.hex_65.hex_5c.Thm_StudentTeacher976_Adaptivity_uniform_advice_from_averaged_teacher_deficits
-- name    : StudentTeacher976.Adaptivity.uniform_advice_from_averaged_teacher_deficits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:44:14.81766+00:00
-- url     : https://prove2.me/theorems/655c63de-bbaf-5393-9192-059629bee68d
-- title:
--   Uniform advice decisions from averaged deficits above a residual threshold
-- statement:
--   Fix a level $i$, a witness presentation $W$ of a language $L$, a polynomial-time query function $q$, and an advised uniform tuple student $f$. One advised oracle algorithm $F$, chosen before all size and threshold parameters, is sound for every input and every supplied table.
--
--   For a length $n$, positive width $k$, positive query count $q(\max(1,nk))$, deficit parameter $1\le d\le k$, and threshold $b\ge k-1$, assume the published student shape and the following averaged condition. For every finite set $V$ of positive $n$-bit words with $|V|>b$,
--
--   $$\binom{|V|}k d\le\sum_{\substack{T\subseteq V\\|T|=k}}(k-|\operatorname{trace}(T)|).$$
--
--   Put
--
--   $$T_0=\left(\left\lfloor\frac{k-d}{d}\right\rfloor+1\right)(n+1).$$
--
--   There is an additional table word $a$ such that
--
--   $$|a|\le20(T_0+1)(\max(k,b)+1)(n+b_W(n)+10),$$
--
--   and, for every $n$-bit input $x$,
--
--   $$F(x,a)\text{ accepts}\quad\Longleftrightarrow\quad x\in L.$$
--
--   The table includes at most $b$ residual positive words and their least witnesses. The displayed bound covers this added table; advice inherited from the student is separately included in the advised computation model. No separate pointwise short-trace or winning assumption is needed. At $b=k-1$, a uniform deficit on every tuple implies this averaged hypothesis and recovers the earlier table bound.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21: induced-set good-pair averaging, greedy reference sets, residual advice, and Algorithm1 with least-witness dictionary. Generalized uniform advice decision from aggregate actual deficits above a residual threshold, using local good-pair recognition and explicit serialization.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.uniform_advice_from_averaged_teacher_deficits (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    ∃ F : Word → Word, InFPAdvice i F ∧
      (∀ x a : Word, (F (tup [x,a])).headD false = true → x ∈ L) ∧
      ∀ n k d b : ℕ, 0 < k → 0 < resource q (n*k) → 0 < d → d ≤ k → k-1 ≤ b →
        TupleStudentShape W n k (resource q (n*k)) f →
        (∀ V : Finset Word, (∀ a ∈ V, a ∈ positiveInputs W n) → b < V.card →
          V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k,
            (k-(fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length)) →
        ∃ a : Word,
          a.length ≤ 20*((((k-d)/d+1)*(n+1))+1)*(max k b+1)*(n+W.length.eval n+10) ∧
          ∀ x : Word, x.length = n → ((F (tup [x,a])).headD false = true ↔ x ∈ L) := by sorry
