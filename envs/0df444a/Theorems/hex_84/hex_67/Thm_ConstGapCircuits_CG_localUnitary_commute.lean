-- Prove2me | Theorems.hex_84.hex_67.Thm_ConstGapCircuits_CG_localUnitary_commute
-- name    : ConstGapCircuits.CG.localUnitary_commute
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:33.914209+00:00
-- url     : https://prove2.me/theorems/84674290-19fa-52f5-a5d1-0b9f523e4c47
-- title:
--   Local unitaries on disjoint supports commute
-- statement:
--   Let $S,T\subseteq\{1,\dots,n\}$ be disjoint sets of qubits. If $U\in\mathrm{LU}(S)$ and $V\in\mathrm{LU}(T)$ are local unitaries, i.e. elements of $\mathrm{SU}(2^n)$ acting on the qubits in $S$ (resp. $T$) and as the identity elsewhere (up to the central phase), then
--
--   $$UV=VU.$$
--
--   In the source this is the locality fact used to count the subgroups that fail to commute element-wise in the applications of Lemma 1.24 (Theorems 2.14, 4.1 and 4.18).
--
--   **Formalization Note** $\mathrm{LU}(S)$ is defined as the commutant (inside $\mathrm{SU}$) of the matrices supported on the complement of $S$; the proof is a double-commutant argument.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 2.14 and Theorem 4.1 (locality of the subgroups LU({i,i+1}))

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.localUnitary_commute {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ∀ a ∈ localUnitary S, ∀ b ∈ localUnitary T, a * b = b * a := by sorry

end ConstGapCircuits
