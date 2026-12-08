-- Prove2me | Theorems.hex_67.hex_8d.Thm_StabExtentRank_lemma_2_7
-- name    : StabExtentRank.lemma_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:53.95738+00:00
-- url     : https://prove2.me/theorems/678d2ff9-9ef2-5156-8b2e-c0381df28c6c
-- title:
--   Lemma 2.7 — maximal commuting Pauli groups
-- statement:
--   Let $s$ be a normalized stabilizer state on $n$ qubits with signed stabilizer group $H_s=\{P\in\mathcal P_n:Ps=s\}$ and phase-free stabilizer group $G_s=\{\bar P:P\in H_s\}$. Then:
--
--   1. the quotient map $\mathcal P_n\to\bar{\mathcal P}_n$ is injective on $H_s$, and $|H_s|=|G_s|=2^n$;
--   2. $G_s$ is a maximal commuting subgroup: any Pauli commuting with all representatives of $G_s$ has its class in $G_s$.
--
--   Conversely, every maximal commuting subgroup $G\le\bar{\mathcal P}_n$ has order $2^n$ and is Clifford-conjugate to
--   $$Z_n=\{Z^x:x\in\mathbb F_2^n\}=\langle Z_1,\dots,Z_n\rangle.$$
--
--   Counting with phase-free groups (and the converse) underlies the random-basis Lemma A.2.
--
--   Differences from the source:
--   - encoding: G is Clifford-conjugate to Z_n → for some Clifford U the set of classes q with U W_p U† ∝ W_q for some p ∈ G equals Z_n; reason: conjugation acts on classes; this is CGC† = Z_n in P̄_n
--   - encoding: G_s is maximal commuting → G_s is the carrier of a maximal commuting subgroup, and every class commuting with all of G_s lies in G_s; reason: both readings of the sentence are stated
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 2.7, p. 8

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.7 (Maximal commuting Pauli groups; arXiv:2610.06819v1, p. 8).
For every stabilizer state `s` on `n` qubits: the quotient map `P_n → P̄_n` is injective on `H_s`,
`|H_s| = |G_s| = 2^n`, and `G_s` is a maximal commuting subgroup: any Pauli class commuting with
all representatives of `G_s` lies in `G_s`. Conversely, every maximal commuting subgroup of `P̄_n`
has order `2^n` and is Clifford-conjugate to `Z_n = {Z^x : x ∈ 𝔽₂^n}`. -/
theorem lemma_2_7 (n : ℕ) :
    (∀ s : QState n, IsStabilizerState s →
      (∀ P ∈ signedStabGroup s, ∀ P' ∈ signedStabGroup s, ∀ p : PBar n,
          InClass P p → InClass P' p → P = P') ∧
      (signedStabGroup s).ncard = 2 ^ n ∧ (pfStabGroup s).ncard = 2 ^ n ∧
      (∃ G : AddSubgroup (PBar n), IsMaxCommuting G ∧ (G : Set (PBar n)) = pfStabGroup s) ∧
      (∀ q : PBar n, (∀ p ∈ pfStabGroup s, PauliCommute p q) → q ∈ pfStabGroup s)) ∧
    (∀ G : AddSubgroup (PBar n), IsMaxCommuting G →
      (G : Set (PBar n)).ncard = 2 ^ n ∧
      ∃ U : Op n, IsCliffordUnitary U ∧
        {q : PBar n | ∃ p ∈ G, ConjClass U p q} = zClasses n) := by sorry

end StabExtentRank
