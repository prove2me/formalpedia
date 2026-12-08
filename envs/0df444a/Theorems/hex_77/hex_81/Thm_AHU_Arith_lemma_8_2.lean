-- Prove2me | Theorems.hex_77.hex_81.Thm_AHU_Arith_lemma_8_2
-- name    : AHU.Arith.lemma_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:47.833669+00:00
-- url     : https://prove2.me/theorems/778115a2-8ff5-53be-aba9-c67ceafc644d
-- title:
--   Lemma 8.2 — Chinese remaindering: u ≡ Σ c_i d_i u_i (mod p)
-- statement:
--   Let $p_0,\dots,p_{k-1}$ be pairwise relatively prime positive integers, $p=\prod_j p_j$, $c_i=p/p_i$ (the product of all $p_j$ except $p_i$), and $d_i=c_i^{-1}\bmod p_i$ (that is, $d_ic_i\equiv1\pmod{p_i}$ and $0\le d_i<p_i$). Then for every integer $u$, with $u_i=u\bmod p_i$, $u\equiv\sum_{i=0}^{k-1}c_id_iu_i\pmod p$ (8.20).
--
--   Differences from the source:
--   - reading: 'a set of integers which are pairwise relatively prime' with residues 0 ≤ u_i < p_i → 0 < p_i for every i and Pairwise IsCoprime p; reason: the residue ranges 0 ≤ u_i < p_i are nonempty only for positive p_i, and u modulo p_i is the residue in [0, p_i); the moduli of §8.5 are positive
--   - generalization: p_0, …, p_{k−1} (k ≥ 1 implicit) → any k : ℕ, including k = 0; reason: at k = 0 the empty product is p = 1 and the statement is trivially true; every k ≥ 1 is an instance
--   - generalization: u the integer with residues (u_0, …, u_{k−1}), 0 ≤ u < p (context of §8.6 and Lemma 8.1) → every integer u, with u_i = u % p_i; reason: the congruence holds for every integer; the integers 0 ≤ u < p are instances
--   - encoding: c_i = p/p_i → c_i = ∏_{j ≠ i} p_j (Finset.univ.erase i); reason: the book's own description "the product of all the p_j's except p_i"; equal to p/p_i since p_i ≠ 0
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 8.2, p. 294

import Mathlib

namespace AHU.Arith

/-- Lemma 8.2 (p. 294), Aho, Hopcroft & Ullman (1974): let `p₀, …, p_{k−1}` be pairwise
relatively prime (positive) integers, `p = ∏ p_j`, `c_i = p / p_i` (the product of all `p_j`
except `p_i`), and `d_i = c_i⁻¹ mod p_i` (`d_i c_i ≡ 1 mod p_i`, `0 ≤ d_i < p_i`).  Then for every
integer `u`, with `u_i = u mod p_i`, `u ≡ ∑_{i=0}^{k−1} c_i d_i u_i (mod p)`. -/
theorem lemma_8_2 (k : ℕ) (p : Fin k → ℤ) (hpos : ∀ i, 0 < p i)
    (hcop : Pairwise fun i j => IsCoprime (p i) (p j))
    (d : Fin k → ℤ) (hd : ∀ i, d i * (∏ j ∈ Finset.univ.erase i, p j) ≡ 1 [ZMOD p i])
    (hd_range : ∀ i, 0 ≤ d i ∧ d i < p i) (u : ℤ) :
    u ≡ ∑ i, (∏ j ∈ Finset.univ.erase i, p j) * d i * (u % p i) [ZMOD ∏ i, p i] := by sorry

end AHU.Arith
