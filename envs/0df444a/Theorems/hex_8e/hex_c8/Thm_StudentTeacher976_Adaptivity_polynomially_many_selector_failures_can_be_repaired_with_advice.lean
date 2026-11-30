-- Prove2me | Theorems.hex_8e.hex_c8.Thm_StudentTeacher976_Adaptivity_polynomially_many_selector_failures_can_be_repaired_with_advice
-- name    : StudentTeacher976.Adaptivity.polynomially_many_selector_failures_can_be_repaired_with_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:47:56.208633+00:00
-- url     : https://prove2.me/theorems/8ec8cdef-1e5b-57e0-949f-db91d76aa133
-- title:
--   Polynomially many failed search inputs can be repaired with advice
-- statement:
--   Let $R$ be a search relation with a polynomial bound $b$ such that every input has some valid answer within that bound:
--
--   $$\forall x\;\exists y,\quad R(x,y)\ \land\ |y|\le b(|x|).$$
--
--   Let $f$ be computed at hierarchy level $i$ with polynomial advice. For each input length $n$, let $C_n$ contain at most $c(n)$ words for some polynomial $c$. Suppose the candidate supplied by $f$ is valid outside the exception cover:
--
--   $$x\notin C_{|x|}\Longrightarrow R(x,f(x)).$$
--
--   Then $R$ has a globally correct selector with polynomial advice:
--
--   $$\exists g\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\quad\forall x,\quad R(x,g(x)).$$
--
--   The bound is needed only for the existence of one valid answer per input. No efficient procedure for choosing those answers is assumed: their values on the polynomial-count exception cover are stored in length-uniform advice. This is the search-output form of repairing polynomially many exceptional inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 total polynomially bounded search; Section3.1 p21 Algorithm1 witness values stored as polynomial advice; AppendixA pp39–40 finite exceptional sizes. Derived bounded-search selector repair principle.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.polynomially_many_selector_failures_can_be_repaired_with_advice (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y ∧ y.length≤b.eval x.length)
    (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ) (hcount : ∀ n,(C n).length≤c.eval n)
    (hcorrect : ∀ x,x∉C x.length → R x (f x)) :
    ∃ g : Word → Word,InFPAdvice i g ∧ ∀ x,R x (g x) := by sorry
