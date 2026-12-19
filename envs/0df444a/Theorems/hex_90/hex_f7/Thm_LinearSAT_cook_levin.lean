-- Prove2me | Theorems.hex_90.hex_f7.Thm_LinearSAT_cook_levin
-- name    : LinearSAT.cook_levin
-- status  : Open
-- author  : @kaoru123XD
-- created : 2026-12-19T01:17:43.154595+00:00
-- url     : https://prove2.me/theorems/90f77a79-7bc9-542e-9ab7-ea4db51ce221
-- title:
--   Cook–Levin completeness for the unrestricted bit language
-- statement:
--   Let $\mathrm{NP}$ use finite nondeterministic multitape machines with a polynomial bound on every computation path. Write $\mathrm{FP}$ for total bit-string functions computed within polynomial time by deterministic transducers. For the language of complete encodings of satisfiable formulas,
--
--   $$
--   \mathrm{SAT}\in\mathrm{NP}\quad\land\quad
--   \forall A\in\mathrm{NP},\ \exists r\in\mathrm{FP},\
--   \forall x,\ x\in A\iff r(x)\in\mathrm{SAT}.
--   $$
--
--   The machines have a read-only endmarked input and finitely many work tapes. One polynomial $(c+1)(n+1)^{d+1}$ bounds a given machine on all inputs and all its paths, with $c,d\in\mathbb N$. Acceptance is existential over the paths.
--
--   This gives both membership and hardness for the exact input language. It connects the linear-time question to the usual polynomial-time classes without assuming a complexity collapse.
-- source:
--   S. Cook, The P versus NP Problem, Clay Mathematics Institute, pp. 4–5, Definitions 3–4, Proposition 1(c) and the Satisfiability paragraphs. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf#page=4 See also S. Cook, STOC 1971, Theorem 1, CNF construction on p. 152, https://www.cs.toronto.edu/~sacook/homepage/1971.pdf and TCS500 Atlas, Group A, Computation.lean, AtlasA.pack, pair, codeNat, Class, P, NP, FP, Reduction and CompleteNP. https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

open AtlasA LinearSAT

theorem LinearSAT.cook_levin :
    CompleteNP SAT := by sorry
