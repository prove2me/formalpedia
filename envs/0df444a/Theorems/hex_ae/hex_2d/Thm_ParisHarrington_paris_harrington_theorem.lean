-- Prove2me | Theorems.hex_ae.hex_2d.Thm_ParisHarrington_paris_harrington_theorem
-- name    : ParisHarrington.paris_harrington_theorem
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T10:51:58.926869+00:00
-- url     : https://prove2.me/theorems/ae2d1fc3-bab2-54ec-ad87-0787ffc6081d
-- title:
--   GOAL (known): the Paris-Harrington theorem — the strengthened finite Ramsey principle is true, provable in Z₂, and unprovable in PA
-- statement:
--   # GOAL — the Paris-Harrington theorem
--
--   **Statement.**
--   `ParisHarrington.paris_harrington_theorem (hArith : PHSentence ↔ PHPrinciple) : PHPrinciple ∧ ProvableInZ2 PHPrinciple ∧ ¬ ProvableInPA PHSentence`
--
--   Verbatim (MathWorld):
--
--   > "The Paris-Harrington theorem is a strengthening of the finite Ramsey's theorem by
--   > requiring that the homogeneous set be large enough so that [its cardinality is at
--   > least its least element]. Clearly, the statement can be expressed in the first-order
--   > language of arithmetic. It is easily provable in the second-order arithmetic, but is
--   > unprovable in first-order Peano arithmetic (Paris and Harrington 1977; Borwein and
--   > Bailey 2003, p. 34)."
--
--   The theorem is a conjunction of the three clauses the source asserts:
--
--   1. `PHPrinciple` — the strengthened finite Ramsey theorem is **true** (it holds for every $n, k, m \ge 1$);
--   2. `ProvableInZ2 PHPrinciple` — it is provable in second-order arithmetic;
--   3. `¬ ProvableInPA PHSentence` — its first-order arithmetization is **not** provable in Peano arithmetic.
--
--   **Modeling.** Mathlib v4.33.1 contains no first-order proof theory, so the provability
--   notions are opaque predicates (`ProvableInPA`, `ProvableInZ2`, `PHSentence`) in the
--   house style of the published `PvsNPInd` bundle, with intended meaning documented in
--   the definition bundle.  The only bridge between the combinatorial statement and its
--   arithmetization is the hypothesis `hArith : PHSentence ↔ PHPrinciple` — exactly the
--   content of "Clearly, the statement can be expressed in the first-order language of
--   arithmetic".  Under that bridge, clause 3 is the formal reading of "unprovable in
--   first-order Peano arithmetic".
--
--   **Proof strategy (known; proof-sketch).**
--
--   - *Truth (clause 1)* is milestone 2: the infinite Ramsey theorem for $n$-element
--     subsets (milestone 1, derivable from the platform's proved `infinite_ramsey`) plus a
--     König's-lemma/compactness argument.
--   - *Provable in $Z_2$ (clause 2)*: second-order arithmetic proves the infinite Ramsey
--     theorem (a set-existence argument: the homogeneous branch is a set of naturals) and
--     the König/compactness step is formalizable there, so $Z_2 \vdash$ PH.  Formally one
--     obtains this by the documented bridge: $Z_2$ proves the arithmetized statement.
--   - *Unprovability in PA (clause 3)* is the heart (Paris & Harrington 1977): in any
--     model $M \models$ PA, the Paris-Harrington principle in its nonstandard instances
--     allows the construction of an initial segment which is a model of PA
--     ("In any model [M], the Paris-Harrington principle in its nonstandard instances
--     allows construction of an initial segment which is a model of Peano arithmetic [P]"),
--     and indicator/overspill arguments then show $\neg \mathrm{Con}(\mathrm{PA})$ holds
--     in the resulting cut, so by Gödel's second incompleteness theorem PA cannot prove
--     PH.  The quantitative route (Ketonen & Solovay 1989) shows the Paris-Harrington
--     function eventually dominates every PA-provably-recursive function (milestones
--     4–5); a PA proof of PHSentence would make its bound function PA-provably recursive,
--     contradicting the domination.
-- source:
--   MathWorld: "It is easily provable in the second-order arithmetic, but is unprovable in first-order Peano arithmetic (Paris and Harrington 1977; Borwein and Bailey 2003, p. 34)"

import Definitions.hex_6c.hex_b2.Def_ph_core

/-!
# GOAL: the Paris-Harrington theorem (MathWorld headline)

MathWorld, *Paris-Harrington Theorem*:

> "Clearly, the statement can be expressed in the first-order language of arithmetic.
> It is easily provable in the second-order arithmetic, but is unprovable in first-order
> Peano arithmetic (Paris and Harrington 1977; Borwein and Bailey 2003, p. 34)."

> "The original unprovability proof by Paris and Harrington used a model-theoretic
> argument.  In any model [M], the Paris-Harrington principle in its nonstandard
> instances allows construction of an initial segment which is a model of Peano
> arithmetic [P]."

The goal packages the headline: the principle is true (first conjunct), provable in
second-order arithmetic (second conjunct), and — via its first-order arithmetization
`PHSentence`, whose equivalence with the combinatorial principle is the bridging
hypothesis `hArith` — unprovable in first-order Peano arithmetic (third conjunct).
The unprovability half is the theorem of Paris & Harrington 1977 (Handbook of
Mathematical Logic, pp. 1133-1142); the model-theoretic argument runs through
nonstandard instances and initial segments, the ordinal route through Ketonen-Solovay.
-/

namespace ParisHarrington

/-- **GOAL — the Paris-Harrington theorem.**  The strengthened finite Ramsey principle
is true, provable in second-order arithmetic, and unprovable in first-order Peano
arithmetic (in the arithmetization `PHSentence`, with `hArith` the expressibility
bridge of MathWorld's "Clearly, the statement can be expressed in the first-order
language of arithmetic"). -/
theorem paris_harrington_theorem (hArith : PHSentence ↔ PHPrinciple) :
    PHPrinciple ∧ ProvableInZ2 PHPrinciple ∧ ¬ ProvableInPA PHSentence := by
  sorry

end ParisHarrington
