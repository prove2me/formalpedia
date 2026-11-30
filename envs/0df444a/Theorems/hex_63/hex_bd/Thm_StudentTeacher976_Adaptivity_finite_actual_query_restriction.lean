-- Prove2me | Theorems.hex_63.hex_bd.Thm_StudentTeacher976_Adaptivity_finite_actual_query_restriction
-- name    : StudentTeacher976.Adaptivity.finite_actual_query_restriction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:52:35.80778+00:00
-- url     : https://prove2.me/theorems/63bdefb4-fa32-5fc6-8107-fdb0c14fb304
-- title:
--   A quadratic-size finite oracle restriction determines an actual execution
-- statement:
--   Fix a finite transition-table oracle machine $M$, an arbitrary Boolean oracle $O$, a binary input $x$, and a deadline $T$. There is a finite set $Q$ consisting exactly of the words queried by $M^O(x)$ before that deadline. It satisfies
--
--   $$|Q|\le T,\qquad \forall q\in Q,\ |q|<T.$$
--
--   The self-delimiting encoding of the list of pairs $(q,O(q))$ has length at most
--
--   $$2T(2T+7).$$
--
--   Every oracle $J$ agreeing with $O$ on $Q$ gives the same entire configuration at all times up to $T$:
--
--   $$\forall t\le T,\quad\operatorname{cfg}(M^J,x,t)=\operatorname{cfg}(M^O,x,t).$$
--
--   The set is fixed before choosing $J$ and contains each query only once. It depends on this particular reference execution, including $x$ and $O$; no polynomial bound on the union over all inputs of one length is asserted. No halting or oracle complexity hypothesis is needed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp20–21 Algorithm1 running a polynomial-clock oracle student using available answers. Operational finite-query restriction supporting that simulation, with the published initially empty query-tape convention and self-delimiting tuple encoding. Oracle substitution context: Gottesman, CMSC858L Spring2023 Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, Section9.4 p4.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.finite_actual_query_restriction (M : OTM) (O : Oracle) (x : Word) (T : ℕ) :
    ∃ Q : Finset Word,
      Q.card ≤ T ∧
      (∀ q, q∈Q ↔ ∃ t, t < T ∧
        (let c := M.runCfg O x t;
          c.state = 3 ∧ q = OTM.readBits c.query c.qhi)) ∧
      (∀ q∈Q,q.length < T) ∧
      (tup (Q.toList.map fun q => tup [q,[O q]])).length ≤ 2*T*(2*T+7) ∧
      ∀ J : Oracle,(∀ q∈Q,J q = O q) →
        ∀ t, t ≤ T → M.runCfg J x t = M.runCfg O x t := by sorry
