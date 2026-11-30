-- Prove2me | Theorems.hex_59.hex_81.Thm_StudentTeacher976_Adaptivity_polynomial_exception_oracle_advice_simulation
-- name    : StudentTeacher976.Adaptivity.polynomial_exception_oracle_advice_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:54:16.903557+00:00
-- url     : https://prove2.me/theorems/5981b094-4152-531c-b57a-334aa7270c41
-- title:
--   Advised oracle simulation with polynomial menus of exceptional queries
-- statement:
--   Fix a hierarchy level $i$, an arbitrary Boolean oracle $O$, a finite oracle machine $M$, a polynomial clock $p$, and a domain $A$ of binary inputs. Let $B$ be an input-aware reply program in the original advised class: $B$ receives the encoded pair consisting of the original input and the current query.
--
--   For each original input length $n$, let $C_n$ be a finite list of query words. Suppose fixed natural-coefficient polynomials $b,c$ bound the menus by
--
--   $$
--   |C_n|\le c(n),\qquad |w|\le b(n)\quad(w\in C_n).
--   $$
--
--   On every actual query state of the original run on an input $x\in A$, before its clock expires, assume that either the first bit returned by $B(x,w)$ equals $O(w)$ or the queried word $w$ belongs to $C_{|x|}$.
--
--   There are globally defined advised functions $D,G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ such that, for every $x\in A$,
--
--   $$
--   D(x)=[\operatorname{accept}_p(M^O,x)],\qquad
--   G(x)=\operatorname{output}_p(M^O,x).
--   $$
--
--   Here the acceptance bit is false when the clocked result has no halting value. No halting assumption is needed for this finite-clock statement.
--
--   The menus cover the relevant queries across all inputs of each length. They may be noncomputable, as may the oracle. One shared polynomially bounded advice word per length stores their answer tables. The domain need not be decidable. This is a finite-advice simulation interface derived from the reference-data method of Algorithm1, with its query-cover premise explicit.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.20–21, finite reference advice and fixed-teacher simulation in Algorithm1. Derived general clocked-oracle finite-advice interface with an explicit polynomial exception-menu hypothesis; not a separately numbered assertion or an assertion that arbitrary presentations satisfy this hypothesis.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.polynomial_exception_oracle_advice_simulation (i : ℕ) (B : Word → Word) (hB : AdviceComputations.InFPAdvice i B)
    (O : Oracle) (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (C : ℕ → List Word) (c b : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hwidth : ∀ n,∀ q∈C n,q.length ≤ b.eval n)
    (hexceptions : ∀ x : Word,x∈A → ∀ t : ℕ,t < p.eval x.length →
      let cfg := M.runCfg O x t
      cfg.state = 3 →
        (B (tup [x,OTM.readBits cfg.query cfg.qhi])).headD false = O (OTM.readBits cfg.query cfg.qhi) ∨
          OTM.readBits cfg.query cfg.qhi ∈ C x.length) :
    ∃ D G : Word → Word,AdviceComputations.InFPAdvice i D ∧ AdviceComputations.InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by sorry
