-- Prove2me | Theorems.hex_62.hex_4b.Thm_StudentTeacher976_Adaptivity_sigma_universal_uniform_query_batch
-- name    : StudentTeacher976.Adaptivity.sigma_universal_uniform_query_batch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:24:13.93584+00:00
-- url     : https://prove2.me/theorems/624b2f19-8f4e-5158-9fac-7456f3b2d63d
-- title:
--   Uniform polynomial query conjunctions preserve the next Sigma level
-- statement:
--   Let $i\ge0$, let $L\in\Sigma_{i+1}^p$, and let $Q$ assign a finite list of binary-word queries to each input. Suppose one globally polynomially clocked original-level oracle function computes the encoded list:
--
--   $$x\longmapsto\langle Q(x)\rangle\in\mathrm{FP}^{\Sigma_i^p}.$$
--
--   Then the language requiring every query in the batch to belong to $L$ remains at the same existential level:
--
--   $$\{x:\forall w\in Q(x)\;w\in L\}\in\Sigma_{i+1}^p.$$
--
--   The query program, its oracle, and all polynomial bounds are fixed before inputs. Its output bound controls both the number and the lengths of the queries. The list may be empty and may contain duplicate queries; each input, including the empty word, is covered. The verification certificates can be bundled into one word of one exact polynomial length in the original input.
--
--   This is closure under uniformly generated polynomial conjunctions of next-level existential checks. The query program uses only its fixed original-level oracle. The result does not assert complement closure or a deterministic procedure for finding the bundled certificate.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4 printedp93/PDFp5 and Section5.5 Theorem5.15 printedpp98–99/PDFpp10–11: bounded existential witness and original-level oracle normal forms. Derived polynomial-conjunction closure by bundling one witness per query. Application interface for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7, simultaneous polynomial query batches.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_universal_uniform_query_batch (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    {x : Word | ∀ w∈Q x,w∈L}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
