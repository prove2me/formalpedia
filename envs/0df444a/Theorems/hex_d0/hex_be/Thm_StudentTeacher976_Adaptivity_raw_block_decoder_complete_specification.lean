-- Prove2me | Theorems.hex_d0.hex_be.Thm_StudentTeacher976_Adaptivity_raw_block_decoder_complete_specification
-- name    : StudentTeacher976.Adaptivity.raw_block_decoder_complete_specification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:55:03.858877+00:00
-- url     : https://prove2.me/theorems/d0bea759-e1cf-560c-b93d-e626e804fffc
-- title:
--   Complete raw-block parser specification at exact sizes
-- statement:
--   Let $r:\mathbb N\to\mathbb N$ be any function. Let $D_r$ be the published total optional raw-block parser: at raw length $s$ it uses $k=r(\max(1,s))$, checks positive dimensions and divisibility, and splits the input into $k$ consecutive equal-length blocks.
--
--   The parser has the following complete data specification.
--
--   1. For positive $n,k$ with $k=r(nk)$, every tuple $X$ of $k$ words of length $n$ satisfies
--
--   $$
--   |\operatorname{concat}(X)|=nk,\qquad D_r(\operatorname{concat}(X))=X.
--   $$
--
--   2. Whenever $D_r(x)$ successfully returns $X$, the computed $k=r(\max(1,|x|))$ and $n=|x|\mathbin{\mathrm{div}}k$ are positive, $X$ has exactly $k$ blocks of length $n$, and
--
--   $$
--   \operatorname{concat}(X)=x.
--   $$
--
--   3. At every positive exact fixed-point size $(n,k)$, each raw word $x$ of length $nk$ has a unique tuple $X$ of that shape with $D_r(x)=X$ and $\operatorname{concat}(X)=x$.
--
--   This is a semantic statement for arbitrary $r$. Computability of the resource function is used separately when realizing the parser as a polynomial-time program. Repeated blocks are allowed, and every bit pattern at a valid construction length is covered.
--
--   **Formalization Note** Successful parsing is represented by `some X`; the resource at the empty length uses the published length-one convention.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3 p19, raw input m=n*k with k=r(m), and AppendixA pp39–40 exact size equations. Derived full data specification of the mission raw-block parser: tuple roundtrip, complete-input success soundness and unique parsing of every valid-length raw word.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.raw_block_decoder_complete_specification (r : ℕ→ℕ) :
    (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      ∀X : List Word,TupleShape n k X → X.flatten.length=n*k ∧ blockInput r X.flatten=some X) ∧
    (∀x : Word,∀X : List Word,blockInput r x=some X →
      0<x.length/resource r x.length ∧ 0<resource r x.length ∧
      TupleShape (x.length/resource r x.length) (resource r x.length) X ∧ X.flatten=x) ∧
    ∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      ∀x : Word,x.length=n*k → ∃!X : List Word,
        TupleShape n k X ∧ blockInput r x=some X ∧ X.flatten=x := by sorry
