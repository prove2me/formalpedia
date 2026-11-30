-- Prove2me | Theorems.hex_9d.hex_4a.Thm_StudentTeacher976_Adaptivity_finite_query_advice_patch
-- name    : StudentTeacher976.Adaptivity.finite_query_advice_patch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:24:12.64164+00:00
-- url     : https://prove2.me/theorems/9d4a4a06-0e0c-5baa-8bd1-d34f83ae2f1f
-- title:
--   Finite query tables correct advised reply programs
-- statement:
--   Let $i$ be a hierarchy level, let $O$ be an arbitrary Boolean oracle on binary words, and let $B$ be a total advised string function in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. Its input encodes an original word $x$ and a query $w$.
--
--   For each original input length $n$, let $C_n$ be a list of query words. Suppose fixed natural-coefficient polynomials $b,c$ satisfy
--
--   $$
--   |C_n|\le c(n),\qquad |w|\le b(n)\quad(w\in C_n).
--   $$
--
--   There is a total advised function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ such that, for all words $x,w$,
--
--   $$
--   \bigl(\operatorname{firstbit}B(x,w)=O(w)\ \lor\ w\in C_{|x|}\bigr)
--   \quad\Longrightarrow\quad
--   \operatorname{firstbit}F(x,w)=O(w).
--   $$
--
--   The first bit of an empty output is taken to be false. Neither the menus nor the oracle need be computable. The advised program is total on all raw binary inputs, and its advice depends only on the length of that raw input.
--
--   This isolates the finite reference-table step used in the source's advice argument. It gives a correction program wherever the baseline is already correct or a query belongs to its length's stored menu. It makes no assertion that a specific game supplies polynomially bounded menus.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.20–21, the polynomial reference set Q and its witnesses used as length advice in Algorithm1. Derived computational interface for storing polynomially many exceptional query answers; the menu hypotheses are explicit, and this is not a separately numbered result of the paper.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.finite_query_advice_patch (i : ℕ) (B : Word → Word) (hB : AdviceComputations.InFPAdvice i B)
    (O : Oracle) (C : ℕ → List Word) (c b : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hwidth : ∀ n,∀ q∈C n,q.length ≤ b.eval n) :
    ∃ F : Word → Word,AdviceComputations.InFPAdvice i F ∧
      ∀ x q : Word,
        (B (tup [x,q])).headD false=O q ∨ q∈C x.length →
          (F (tup [x,q])).headD false=O q := by sorry
