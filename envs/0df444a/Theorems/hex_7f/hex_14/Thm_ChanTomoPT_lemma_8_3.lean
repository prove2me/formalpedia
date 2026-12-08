-- Prove2me | Theorems.hex_7f.hex_14.Thm_ChanTomoPT_lemma_8_3
-- name    : ChanTomoPT.lemma_8_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:21.493419+00:00
-- url     : https://prove2.me/theorems/7f140dfa-088d-5380-b5fe-23f8b6c169fb
-- title:
--   Lemma 8.3 — from weak (diagonal-phase) to diamond-norm isometry tomography, error 98ε, failure 2η
-- statement:
--   Let $d_1\le d_2$ be positive integers and $\mathcal A$ an algorithm that, using queries to an isometry channel $\mathcal V=V(\cdot)V^\dagger$, outputs an isometry $\widehat V$ with $\mathbb P[\exists$ diagonal unitary $\Phi$, $\|V\Phi-\widehat V\|_{op}\le\varepsilon\le1/8]\ge1-\eta$. Then an algorithm using $\mathcal A$ twice in parallel outputs an isometry $\widehat V'$ with $\mathbb P[\|\mathcal V-\widehat{\mathcal V}'\|_\diamond\le98\varepsilon]\ge1-2\eta$.
--
--   Differences from the source:
--   - reading: "uses A twice in parallel" → a tester of the same kind with exactly 2m queries (m the query count of A); reason: the structural claim is kept by the query count
--   - reading: an algorithm A → both sequential testers (Definition 2.11) and parallel testers (Definition 2.10), each giving a tester of the same kind; reason: covers both readings of "algorithm"
--   - encoding: diagonal unitary Φ → diagonal φ with |φ_j| = 1; reason: Lean encoding
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 8.3, p. 73

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 8.3** (arXiv:2604.17369v2, Lemma 8.3, p. 73). Let `d1 ≤ d2` be positive integers. Let
`A` be an algorithm for weak isometry channel tomography: using queries to `V = V(·)V†`, it outputs
an isometry estimate `V̂ : ℂ^{d1} → ℂ^{d2}` with
`P[∃ diagonal unitary Φ : ℂ^{d1} → ℂ^{d1}, ‖VΦ − V̂‖_op ≤ ε ≤ 1/8] ≥ 1 − η` (163) for every
isometry `V`. Then there is an algorithm for isometry channel tomography that uses `A` twice in
parallel and outputs an isometry estimate `V̂′` with `P[‖V − V̂′‖_⋄ ≤ 98ε] ≥ 1 − 2η`.

`A` is a tester with `m` queries whose outcomes are labelled by isometries; "twice in parallel"
is a tester with `2m` queries. Both kinds of algorithm are covered: a sequential `A` (Definition
2.11) gives a sequential tester, and a parallel `A` (Definition 2.10) a parallel tester. A diagonal
unitary is `diagonal φ` with `|φ j| = 1`. -/
theorem lemma_8_3 (d1 d2 : ℕ) (hd1 : 0 < d1) (h12 : d1 ≤ d2) (ε η : ℝ) (hε : ε ≤ 1 / 8)
    (m : ℕ) {ι : Type} :
    (∀ (A : SeqTester (Fin d1) (Fin d2) m ι) (est : ι → Matrix (Fin d2) (Fin d1) ℂ),
      (∀ i, IsIsometry (est i)) →
      (∀ V : Matrix (Fin d2) (Fin d1) ℂ, IsIsometry V →
        1 - η ≤ succProb A.T (isoChan V)
          {i | ∃ φ : Fin d1 → ℂ, (∀ j, ‖φ j‖ = 1) ∧ opNorm (V * diagonal φ - est i) ≤ ε}) →
      ∃ (ι' : Type) (A' : SeqTester (Fin d1) (Fin d2) (2 * m) ι')
        (est' : ι' → Matrix (Fin d2) (Fin d1) ℂ), (∀ i, IsIsometry (est' i)) ∧
        ∀ V : Matrix (Fin d2) (Fin d1) ℂ, IsIsometry V →
          1 - 2 * η ≤ succProb A'.T (isoChan V)
            {i | diamondDist (isoChan V) (isoChan (est' i)) ≤ 98 * ε}) ∧
    (∀ (A : ParTester (Fin d1) (Fin d2) m ι) (est : ι → Matrix (Fin d2) (Fin d1) ℂ),
      (∀ i, IsIsometry (est i)) →
      (∀ V : Matrix (Fin d2) (Fin d1) ℂ, IsIsometry V →
        1 - η ≤ succProb A.T (isoChan V)
          {i | ∃ φ : Fin d1 → ℂ, (∀ j, ‖φ j‖ = 1) ∧ opNorm (V * diagonal φ - est i) ≤ ε}) →
      ∃ (ι' : Type) (A' : ParTester (Fin d1) (Fin d2) (2 * m) ι')
        (est' : ι' → Matrix (Fin d2) (Fin d1) ℂ), (∀ i, IsIsometry (est' i)) ∧
        ∀ V : Matrix (Fin d2) (Fin d1) ℂ, IsIsometry V →
          1 - 2 * η ≤ succProb A'.T (isoChan V)
            {i | diamondDist (isoChan V) (isoChan (est' i)) ≤ 98 * ε}) := by sorry

end ChanTomoPT
