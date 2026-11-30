-- Prove2me | Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_batch_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:48.751129+00:00
-- url     : https://prove2.me/theorems/8c383715-f275-4463-be35-7fc30b9625fc
-- title:
--   Uniform oracle computation on encoded batches
-- statement:
--   Let $i\ge0$ and let $f$ be a binary-word function in $\mathrm{FP}^{\Sigma_i^p}$. There is one uniform polynomial-time oracle function $G$ at the same hierarchy level such that every finite list of words is mapped componentwise under the fixed tuple encoding:
--
--   $$
--   G(\langle x_1,\ldots,x_k\rangle)
--   =\langle f(x_1),\ldots,f(x_k)\rangle
--   \qquad(k\ge0).
--   $$
--
--   The program, its fixed oracle language, and its global polynomial clock are chosen before the input list and its length. Running time is measured in the encoded input length. The empty batch is included, the order of entries is preserved, and no advice is used.
--
--   This closure property implements the batch transformations used by the parallel-query game and its causal history translators. It applies an already supplied uniform oracle function to an encoded batch; the total encoded input size controls both the number and the lengths of its entries.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 polynomial parallel-query batches and uniform student computation; §3.1 pp.19–21 witness tuples, candidate batches and Algorithm1. Operational encoded-batch closure from the fixed oracle-machine model; polynomial repetition and substitution as in Gottesman, CMSC858L Spring2023 Lecture9, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p.4.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_batch_map
    (i : ℕ) (f : Word → Word) (hf : InFP i f) :
    ∃ G : Word → Word,InFP i G ∧ ∀ l : List Word,G (tup l)=tup (l.map f) := by sorry
