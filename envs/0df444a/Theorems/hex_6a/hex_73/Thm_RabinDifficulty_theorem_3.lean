-- Prove2me | Theorems.hex_6a.hex_73.Thm_RabinDifficulty_theorem_3
-- name    : RabinDifficulty.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:48:55.865941+00:00
-- url     : https://prove2.me/theorems/6a73b49d-c8db-5351-8571-b2bd379699f9
-- title:
--   Theorem 3 — for every computable $h$ a $0$-$1$ valued computable $f$, primitive recursive in $h$, with $h(n)<F_L(n)$ almost everywhere for every system computing $f$
-- statement:
--   **Theorem 3.** Let $m$ be any measure on proofs and $h$ a computable function. There exists a computable function $f$ assuming only the values $0,1$ and primitive recursive in $h$ such that for every system $(L,\omega)$ which computes $f$, $h(n)<F_L(n)$ for almost all integers $n$.
--
--   Differences from the source:
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - reading: rules 'produce' their conclusion from premises with 'variable words'; proofs and theorems 'defined in the usual way' (p. 3) → one assignment of words on the alphabet, the empty word included, to the variables (named by naturals, so a variable may recur), shared by all premises and the conclusion; each instantiated premise must occur earlier in the proof (a word may serve several premises); a proof is a nonempty word sequence, repetitions allowed, and proves its last word; reason: the report does not fix these conventions; these are Post's canonical-system conventions with the most permissive choices
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
--   - reading: 'integer' (values of m, arguments and values of functions, members of sets) → natural numbers ℕ; reason: the report codes integers by numerals n̄ = n+1 strokes, which exist for n ≥ 0 only
--   - reading: 'computable', 'recursive' function → PostComputable f: some pair (L, ω) computes f in the sense of Definition 2; reason: this is the report's own definition of computable (recursive), Definition 2, p. 7
--   - encoding: 'primitive recursive in h' → PrimrecIn h f (Nat.Primrec's generators plus the oracle h); reason: the standard inductive definition of relative primitive recursion
--   - encoding: F_L(n) = min over proofs P of ω n̄ = (f(n))‾ in L of m(L,P) (Definition 3) → lengthFn m L ω f n := sInf of the set of these values in ℕ; reason: whenever (L, ω) computes f the set is nonempty and sInf is the attained minimum; F_L is only used for computing pairs
--   - encoding: 'for almost all integers n' → ∀ᶠ n in Filter.atTop; reason: all but finitely many n; the threshold may depend on the system (as in the proof)
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Theorem 3, p. 10

import Mathlib
import Definitions.hex_df.hex_35.Def_RabinDifficulty_lengthFn
import Definitions.hex_b4.hex_a6.Def_RabinDifficulty_PrimrecIn

namespace RabinDifficulty

open PostSystem

/-- Theorem 3 (p. 10, PDF 13): for every measure on proofs `m` and every computable `h` there is
a computable function `f` assuming only the values `0, 1` and primitive recursive in `h` such
that for every pair `(L, ω)` computing `f`, `h(n) < F_L(n)` for almost all integers `n`. -/
theorem theorem_3 (m : ProofMeasure) (h : ℕ → ℕ) (hh : PostComputable h) :
    ∃ f : ℕ → ℕ, PostComputable f ∧ (∀ n, f n = 0 ∨ f n = 1) ∧ PrimrecIn h f ∧
      ∀ (L : PostSystem) (ω : Word), Computes L ω f →
        ∀ᶠ n in Filter.atTop, h n < lengthFn m L ω f n := by sorry

end RabinDifficulty
