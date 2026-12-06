-- Prove2me | Theorems.hex_d1.hex_01.Thm_PvsNP_low_degree_extension_approximation_requires_table_queries
-- name    : PvsNP.low_degree_extension_approximation_requires_table_queries
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:40:38.731142+00:00
-- url     : https://prove2.me/theorems/d1017ffe-910a-5ab6-89c4-d3dcf006fd2e
-- title:
--   A query lower bound for approximate low-degree extensions with degree slack
-- statement:
--   Let $F$ be a finite field, $I$ a finite set of table keys, and $S$ the product of a full field grid $F^n$ and a finite set of internal coin outcomes. Let $P$ and $Q_i$ for $i\in I$ be polynomials of total degree at most $D$, with $P\ne Q_i$ for every $i$. The polynomials may be chosen independently.
--
--   On each sample $s\in S$, record the sequence of keys queried on a base table. The answer for alternative $i$ is required to agree with the base answer whenever that sequence misses $i$. Suppose the answers disagree with the values of their corresponding polynomials on at most $e$ samples for each table. Write $L$ for the sum of the base sequence lengths over all samples. Then
--
--   $$
--   |I|\,|S|\,|F| \le |I|D\,|S|+(2e|I|+L)|F|.
--   $$
--
--   This applies to an adaptive evaluator on a zero table and alternatives obtained by changing one table entry. In that application the polynomials need only agree with the appropriate table on the indexing grid. Distinctness follows at the changed entry.
-- source:
--   Original adaptive-query counting argument using Schwartz, Fast Probabilistic Algorithms for Verification of Polynomial Identities (1980), Lemma 1, https://doi.org/10.1145/322217.322225. The polynomial-extension setting appears in Ben-Sasson et al. (2006), Definition 6.3, https://people.csail.mit.edu/madhu/papers/2005/bghsv2-full.pdf#page=24.

import Mathlib

open scoped BigOperators

set_option autoImplicit false

theorem PvsNP.low_degree_extension_approximation_requires_table_queries {I F Coin : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F] [Fintype Coin]
    (n D : ℕ) (P : MvPolynomial (Fin n) F) (Q : I → MvPolynomial (Fin n) F)
    (distinct : ∀ i, P ≠ Q i) (degreeP : P.totalDegree ≤ D)
    (degreeQ : ∀ i, (Q i).totalDegree ≤ D)
    (queryList : ((Fin n → F) × Coin) → List I)
    (answerP : ((Fin n → F) × Coin) → F)
    (answerQ : I → ((Fin n → F) × Coin) → F)
    (errors : ℕ) (stable : ∀ i s, i ∉ queryList s → answerQ i s = answerP s) :
    let size := Fintype.card ((Fin n → F) × Coin)
    let alphabet := Fintype.card F
    let entries := Fintype.card I
    let disagreements := fun (f g : ((Fin n → F) × Coin) → F) =>
      by
        exact (@Finset.filter _ (fun s => f s ≠ g s) (fun _ => Classical.propDecidable _) Finset.univ).card
    disagreements (fun s => MvPolynomial.eval s.1 P) answerP ≤ errors →
    (∀ i, disagreements (fun s => MvPolynomial.eval s.1 (Q i)) (answerQ i) ≤ errors) →
    entries * size * alphabet ≤
      entries * (D * size) + (2 * errors * entries + ∑ s, (queryList s).length) * alphabet := by sorry
