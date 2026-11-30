-- Prove2me | Theorems.hex_7d.hex_34.Thm_StudentTeacher976_Adaptivity_polynomially_sparse_word_functions_have_advice
-- name    : StudentTeacher976.Adaptivity.polynomially_sparse_word_functions_have_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:42:29.16521+00:00
-- url     : https://prove2.me/theorems/7d34b75d-3300-5788-9030-4cb57e07de58
-- title:
--   Polynomially supported bounded word functions have polynomial advice
-- statement:
--   Let $g$ be an arbitrary word-valued function. Suppose its output length is bounded by a polynomial $b$. For each input length $n$, let $C_n$ be a list of at most $c(n)$ words, where $c$ is a polynomial. Assume every input where $g$ is nonempty occurs in the list for its own length:
--
--   $$|g(x)|\le b(|x|),\qquad g(x)\ne[]\Longrightarrow x\in C_{|x|}.$$
--
--   Then $g$ is computable with polynomial advice at every hierarchy level:
--
--   $$\forall i\ge0,\qquad g\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   The lists and the function values need not be uniformly computable. Advice stores the input-value pairs for the listed inputs of its own length, with empty output elsewhere. Wrong-length entries and duplicates in $C_n$ are allowed; only the list's cardinality bound matters. This is the word-valued form of a sparse advice table, suitable for storing polynomially many witness values rather than only membership bits.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p21 Algorithm1 advice: the polynomial-size set Q together with the least witness for each element; AppendixA pp39–40 finite exceptional sizes. Derived bounded word-valued sparse-table principle underlying witness-value advice.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.polynomially_sparse_word_functions_have_advice (g : Word → Word) (C : ℕ → List Word) (c b : Polynomial ℕ)
    (hcount : ∀ n,(C n).length≤c.eval n)
    (hbound : ∀ x,(g x).length≤b.eval x.length)
    (hsupport : ∀ x,g x≠[] → x∈C x.length) :
    ∀ i : ℕ,AdviceComputations.InFPAdvice i g := by sorry
