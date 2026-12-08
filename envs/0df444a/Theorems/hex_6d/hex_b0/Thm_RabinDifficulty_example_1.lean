-- Prove2me | Theorems.hex_6d.hex_b0.Thm_RabinDifficulty_example_1
-- name    : RabinDifficulty.example_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:27.348416+00:00
-- url     : https://prove2.me/theorems/6db0ab7e-ddb4-5670-b4dd-4655199c276d
-- title:
--   Example 1 — the length of a proof is a measure on proofs
-- statement:
--   **Example 1.** The length $l(P)$ of a proof (the number of words in the sequence $P$) is a measure on proofs: $l$ satisfies conditions (a)-(c) of Definition 1 — it is primitive recursive, for every system $L$ and number $n$ only finitely many proofs of $L$ have length $\le n$, and their number $\nu(L,n)$ is primitive recursive in $(L,n)$.
--
--   Differences from the source:
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - reading: rules 'produce' their conclusion from premises with 'variable words'; proofs and theorems 'defined in the usual way' (p. 3) → one assignment of words on the alphabet, the empty word included, to the variables (named by naturals, so a variable may recur), shared by all premises and the conclusion; each instantiated premise must occur earlier in the proof (a word may serve several premises); a proof is a nonempty word sequence, repetitions allowed, and proves its last word; reason: the report does not fix these conventions; these are Post's canonical-system conventions with the most permissive choices
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Example 1, p. 5

import Mathlib
import Definitions.hex_55.hex_75.Def_RabinDifficulty_ProofMeasure

namespace RabinDifficulty

open PostSystem

/-- Example 1 (p. 5, PDF 8): the length `l(P)` of a proof (the number of words in the sequence
`P`) is a measure on proofs, i.e. it satisfies conditions (a)-(c) of Definition 1. -/
theorem example_1 : IsProofMeasure (fun (_ : PostSystem) (P : List Word) => P.length) := by sorry

end RabinDifficulty
