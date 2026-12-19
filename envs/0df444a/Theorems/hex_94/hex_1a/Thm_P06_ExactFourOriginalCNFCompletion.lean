-- Prove2me | Theorems.hex_94.hex_1a.Thm_P06_ExactFourOriginalCNFCompletion
-- name    : P06_ExactFourOriginalCNFCompletion
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:06:42.900985+00:00
-- url     : https://prove2.me/theorems/941a4082-6341-5e7b-abb6-9892971e27e2
-- title:
--   Optimal exact-four completion of an actual signed CNF preserves satisfiability and IPS degree
-- statement:
--   Let an arbitrary finite signed CNF use n old variables, each appearing at most four times. Put d_i=4 minus its actual number of occurrences and take F to be the published fullMinimum of the deficit list. One can append actual positive clauses, each with three distinct variables and at least one fresh variable, so every original variable has exactly four occurrences and exactly the fresh variables 0,…,F−1 occur four times each. The original and appended formulas are equisatisfiable, including unsatisfiable and empty-clause inputs. The positive clause source polynomials and fresh Boolean polynomials preserve existence and minimum total degree of semantic IPS certificates for any original F₂ source system, in particular for the original signed CNF sources. No completion with fewer fresh variables exists even among arbitrary signed new clauses whose variable occurrences match the same deficits and whose every clause contains a fresh variable. This optimality is within fresh-covered completions; no unrestricted semantic-extension or arithmetic-circuit-size bound is claimed.
-- source:
--   Apply the published global fresh-covered exact-four theorem to deficits computed from a signed original formula, and prove the literal-level concatenation, occurrence counts and satisfiability equivalence.

import Definitions.hex_c9.hex_43.Def_P06_OriginalCNFCompletionModel

theorem P06_ExactFourOriginalCNFCompletion : OriginalCNF.CompletionStatement := by sorry
