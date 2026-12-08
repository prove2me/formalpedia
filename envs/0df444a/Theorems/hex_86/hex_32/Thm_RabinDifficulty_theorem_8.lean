-- Prove2me | Theorems.hex_86.hex_32.Thm_RabinDifficulty_theorem_8
-- name    : RabinDifficulty.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:39.640251+00:00
-- url     : https://prove2.me/theorems/8632f378-1d45-5441-b4fe-896765f345bc
-- title:
--   Theorem 8 (corrected: 'the system F' read as L) — a Post system representing every recursive set is undecidable
-- statement:
--   **Theorem 8.** Let $L$ be a Post system such that for every recursive set $S$ there exists a word $\omega_S$ on the alphabet of $L$ such that $(L,\omega_S)$ computes the characteristic function of $S$. Then $L$ is undecidable. The statement involves no measure on proofs.
--
--   Differences from the source:
--   - correction: 'The system F is undecidable' → ¬ L.IsDecidable; reason: typo: L is the only system in the statement, and the proof concludes 'Thus L is undecidable' (p. 17, PDF 20)
--   - encoding: a Post system has an arbitrary finite alphabet a_1,…,a_n containing | and =, finitely many axioms on it and finitely many production rules (p. 3; pp. 6-7) → symbols are natural numbers, | = 0 and = = 1; a system is a presentation (list of extra symbols, list of axioms, list of rules; alphabet = |, = and the listed symbols); an off-alphabet axiom or a rule with an off-alphabet fixed word or a conclusion variable occurring in no premise is never used; reason: every Post system of p. 3 has a presentation and every presentation denotes the Post system obtained by deleting its unusable axioms and rules, so the quantifiers range over the same systems; the lists give the Primcodable encoding needed for 'primitive recursive' in Definition 1
--   - reading: rules 'produce' their conclusion from premises with 'variable words'; proofs and theorems 'defined in the usual way' (p. 3) → one assignment of words on the alphabet, the empty word included, to the variables (named by naturals, so a variable may recur), shared by all premises and the conclusion; each instantiated premise must occur earlier in the proof (a word may serve several premises); a proof is a nonempty word sequence, repetitions allowed, and proves its last word; reason: the report does not fix these conventions; these are Post's canonical-system conventions with the most permissive choices
--   - reading: 'recursive set' S → RecursiveSet S: the characteristic function (1 on S, 0 off S) is PostComputable; reason: the Introduction calls the decision problem of S solvable iff S is recursive; Definition 4 (sets) compares sets through their characteristic functions
--   - reading: 'undecidable' (not defined in the report) → ¬ L.IsDecidable: the set {k | ⊢_L wordNumbering k} is not recursive, for the bijective base-a Gödel numbering of the words on the alphabet of L; reason: the proof uses 'a fixed Gödel numbering of all words on the alphabet of L assuming all integers as values'
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Theorem 8, p. 16

import Mathlib
import Definitions.hex_f3.hex_86.Def_RabinDifficulty_Computes

namespace RabinDifficulty

open PostSystem

/-- Theorem 8 (p. 16, PDF 19), with "the system F" read as `L`: if for every recursive set `S`
there is a word `ω_S` on the alphabet of `L` such that `(L, ω_S)` computes the characteristic
function of `S`, then `L` is undecidable. -/
theorem theorem_8 (L : PostSystem)
    (hL : ∀ S : Set ℕ, RecursiveSet S → ∃ ω : Word, Computes L ω (charFn S)) :
    ¬ L.IsDecidable := by sorry

end RabinDifficulty
