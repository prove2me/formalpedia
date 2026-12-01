-- Prove2me | Theorems.hex_8c.hex_a7.Thm_StudentTeacher976_Adaptivity_sigma_existential_uniform_query_batch
-- name    : StudentTeacher976.Adaptivity.sigma_existential_uniform_query_batch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:40:21.585465+00:00
-- url     : https://prove2.me/theorems/8ca7fb8e-53be-5561-8b78-cbd9a179b85d
-- title:
--   Existential uniform query batches preserve the next Sigma level
-- statement:
--   Let $i\ge0$, let $L\in\Sigma_{i+1}^p$, and let $Q$ be a finite word-query list computed by one original-level uniform oracle program:
--
--   $$x\longmapsto\langle Q(x)\rangle\in\mathrm{FP}^{\Sigma_i^p}.$$
--
--   The language requiring at least one query to belong to $L$ remains at the same existential level:
--
--   $$\{x:\exists w\in Q(x)\;w\in L\}\in\Sigma_{i+1}^p.$$
--
--   The program uses its fixed original-level oracle and has one polynomial clock on every input. Its encoded output bounds the length of each potential selected query. The list may be empty or contain repeated queries. An empty list rejects in this existential condition. Empty inputs and zero witness widths are included.
--
--   This is uniform polynomial union closure for next-level existential languages. A selected query and its verification witness fit into one certificate of one exact polynomial length in the original input. Membership at this level does not give an original-level deterministic procedure for finding the successful query or its witness.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4 printedp93/PDFp5 and Section5.5 Theorem5.15 printedpp98–99/PDFpp10–11: bounded existential and oracle normal forms. Derived uniform polynomial-union closure by guessing a selected query and its certificate. Application interface for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7, existential success among simultaneous polynomially many queries.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_existential_uniform_query_batch (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    {x : Word | ∃ w∈Q x,w∈L}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
