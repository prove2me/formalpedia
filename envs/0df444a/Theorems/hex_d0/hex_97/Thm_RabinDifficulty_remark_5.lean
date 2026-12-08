-- Prove2me | Theorems.hex_d0.hex_97.Thm_RabinDifficulty_remark_5
-- name    : RabinDifficulty.remark_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:01.12375+00:00
-- url     : https://prove2.me/theorems/d0972ef3-a884-5647-af40-c77692a71edf
-- title:
--   Remark 5 — a decidable system admits a recursive set harder than every recursive set it represents
-- statement:
--   **Remark 5.** For every measure on proofs and every decidable Post system $L$ there exists a recursive set $S$ whose decision problem is more difficult than the decision problems of all recursive sets $T$ representable in $L$: $T\prec S$ for every $T$ such that some $(L,\omega)$ computes the characteristic function of $T$.
--
--   Differences from the source:
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - reading: rules 'produce' their conclusion from premises with 'variable words'; proofs and theorems 'defined in the usual way' (p. 3) → one assignment of words on the alphabet, the empty word included, to the variables (named by naturals, so a variable may recur), shared by all premises and the conclusion; each instantiated premise must occur earlier in the proof (a word may serve several premises); a proof is a nonempty word sequence, repetitions allowed, and proves its last word; reason: the report does not fix these conventions; these are Post's canonical-system conventions with the most permissive choices
--   - encoding: a measure on proofs m(L,P) defined for pairs with P a proof of L, fixed in any given discussion; 'm is primitive recursive', 'ν is primitive recursive' (Definition 1) → an explicit, universally quantified m : ProofMeasure, a total function PostSystem → List Word → ℕ with Primrec₂ m, finiteness, and Primrec₂ ν for the Primcodable encoding; reason: being a proof is primitive recursive, so measures on proofs and their total primitive recursive extensions correspond; values off proofs are never used; the report's results 'apply to any measure on proofs satisfying the axioms' (p. 2)
--   - reading: 'recursive set' S → RecursiveSet S: the characteristic function (1 on S, 0 off S) is PostComputable; reason: the Introduction calls the decision problem of S solvable iff S is recursive; Definition 4 (sets) compares sets through their characteristic functions
--   - encoding: g ≺ f for computable f, g: a system M computing g with, for every L computing f, an n₀ such that n₀ < n → F_M(n) < F_L(n) (Definition 4) → Harder m g f := PostComputable f ∧ ∃ M ω', Computes M ω' g ∧ ∀ L ω, Computes L ω f → ∃ n₀, ∀ n, n₀ < n → lengthFn m M ω' g n < lengthFn m L ω f n; reason: the definition is made for computable f; g is computable because M computes it; the measure is the fixed m of the discussion
--   - reading: 'decidable system L' (not defined in the report) → L.IsDecidable: the set {k | ⊢_L wordNumbering k} is recursive, for the bijective base-a Gödel numbering of the words on the alphabet of L; reason: the proof of Theorem 8 uses 'a fixed Gödel numbering of all words on the alphabet of L assuming all integers as values'
--   - reading: 'recursive sets representable in L' → sets T such that (L, ω) computes the characteristic function of T for some word ω; reason: the sense of representability in Theorem 8; such T are recursive
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Remark 5, p. 17

import Mathlib
import Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder

namespace RabinDifficulty

open PostSystem

/-- Remark 5 (p. 17, PDF 20): for every measure on proofs and every decidable Post system `L`
there is a recursive set `S` whose decision problem is more difficult than the decision problem
of every recursive set `T` representable in `L` (some `(L, ω)` computes the characteristic
function of `T`). -/
theorem remark_5 (m : ProofMeasure) (L : PostSystem) (hL : L.IsDecidable) :
    ∃ S : Set ℕ, RecursiveSet S ∧
      ∀ T : Set ℕ, (∃ ω : Word, Computes L ω (charFn T)) → HarderSet m T S := by sorry

end RabinDifficulty
