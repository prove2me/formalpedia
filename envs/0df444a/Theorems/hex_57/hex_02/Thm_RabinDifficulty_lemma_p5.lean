-- Prove2me | Theorems.hex_57.hex_02.Thm_RabinDifficulty_lemma_p5
-- name    : RabinDifficulty.lemma_p5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:27.340552+00:00
-- url     : https://prove2.me/theorems/5702b831-b5d0-53e1-8f74-8397521fa5b7
-- title:
--   Lemma (unnumbered, p. 5) (corrected: computable listing) — the proofs of measure at most n can be listed effectively
-- statement:
--   **Lemma.** If $m$ is a measure on proofs then there is an effective procedure which, given a system $L$ and a number $n$, finds all proofs $P_1,\dots,P_k$ ($k=\nu(L,n)$) of $L$ with $m(L,P_i)\le n$. Formally: there is a computable function $(L,n)\mapsto$ list of proofs whose value at $(L,n)$ lists each proof $P$ of $L$ with $m(L,P)\le n$ exactly once and nothing else; its length is $\nu(L,n)$.
--
--   Differences from the source:
--   - correction: 'there exists an effective primitive recursive procedure' (with a handwritten 'doubtful' in the margin beside the underlined 'primitive', PDF 8) → there exists a computable procedure (Mathlib Computable₂ on the Primcodable encoding); reason: the primitive recursive version is false: take L₀ with one axiom (its proofs are the sequences of that axiom, one of each length) and an Ackermann-type strictly increasing A with primitive recursive graph and A(k) ≥ k; set m(L₀,P) = k if |P| = A(k), m(L₀,P) = |P| otherwise, and m = length on other systems; m and ν are primitive recursive and (b) holds, but the listing at (L₀, n) must output the proof of length A(n), whose code is ≥ A(n), so no primitive recursive procedure lists them; the computable version holds for every measure by searching proofs in code order until ν(L,n) have been found
--   - reading: 'find all proofs P_1,…,P_k (k = ν(L,n))' → a list without repetitions whose members are exactly the proofs P of L with m(L,P) ≤ n, and whose length is ν(L,n); reason: the procedure outputs the finite set of these proofs
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - reading: rules 'produce' their conclusion from premises with 'variable words'; proofs and theorems 'defined in the usual way' (p. 3) → one assignment of words on the alphabet, the empty word included, to the variables (named by naturals, so a variable may recur), shared by all premises and the conclusion; each instantiated premise must occur earlier in the proof (a word may serve several premises); a proof is a nonempty word sequence, repetitions allowed, and proves its last word; reason: the report does not fix these conventions; these are Post's canonical-system conventions with the most permissive choices
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Lemma (unnumbered, p. 5), p. 5

import Mathlib
import Definitions.hex_55.hex_75.Def_RabinDifficulty_ProofMeasure

namespace RabinDifficulty

open PostSystem

/-- Lemma (unnumbered, p. 5, PDF 8), corrected from "primitive recursive" to "computable"
procedure: for every measure on proofs `m` there is a computable procedure which, given a system
`L` and a number `n`, lists all proofs `P_1, …, P_k` (`k = ν(L,n)`) of `L` with `m(L,P_i) ≤ n`,
each exactly once. -/
theorem lemma_p5 (m : ProofMeasure) :
    ∃ list : PostSystem → ℕ → List (List Word), Computable₂ list ∧
      ∀ (L : PostSystem) (n : ℕ), (list L n).Nodup ∧ (list L n).length = nu m L n ∧
        ∀ P, P ∈ list L n ↔ (L.IsProof P ∧ m L P ≤ n) := by sorry

end RabinDifficulty
