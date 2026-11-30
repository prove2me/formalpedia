-- Prove2me | Theorems.hex_7a.hex_b4.Thm_StudentTeacher976_Adaptivity_bounded_length_advice_realization
-- name    : StudentTeacher976.Adaptivity.bounded_length_advice_realization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:49:10.530711+00:00
-- url     : https://prove2.me/theorems/7ab486e4-4582-5a1b-88c3-eaa852831dba
-- title:
--   One polynomial advice word realizes a function on every shorter input
-- statement:
--   Let $f$ be a string-valued function in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. There are a fixed uniform oracle function $H\in\mathrm{FP}^{\Sigma_i^p}$, a polynomial $B$, and advice words $a(n)$ of length at most $B(n)$ such that one advice word at bound $n$ works for every input of length at most $n$:
--
--   $$\forall n\ \forall x\in\{0,1\}^{\le n},\qquad H(\langle x,a(n)\rangle)=f(x).$$
--
--   The advice may be uncomputable, but depends only on the bound $n$. The same $H$ and polynomial are chosen before all bounds and all inputs. This replaces exact-length advice by bounded-length advice, which is needed when the length of an intermediate string varies between inputs of one original length.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 length-uniform polynomial advice; Section3.1 pp20–21 Algorithm1 fixed-size advice for polynomially many simulations; AppendixA pp39–40 conversion between decision and search-input sizes. Supporting advice-bundling construction: concatenate exact-length advice for all lengths from zero to the bound, then select the original input length.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.bounded_length_advice_realization (i : ℕ) (f : Word → Word) (hf : InFPAdvice i f) :
    ∃ (H : Word → Word) (b : Polynomial ℕ) (a : ℕ → Word),
      InFP i H ∧ (∀ n,(a n).length ≤ b.eval n) ∧
      ∀ (n : ℕ) (x : Word),x.length ≤ n → H (tup [x,a n]) = f x := by sorry
