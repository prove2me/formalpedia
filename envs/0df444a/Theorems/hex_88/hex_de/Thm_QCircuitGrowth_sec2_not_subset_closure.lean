-- Prove2me | Theorems.hex_88.hex_de.Thm_QCircuitGrowth_sec2_not_subset_closure
-- name    : QCircuitGrowth.sec2_not_subset_closure
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:43.219004+00:00
-- url     : https://prove2.me/theorems/88de0bc3-739e-56a4-aed9-315d7eadf803
-- title:
--   Section II — $U^B(k+1)\not\subseteq\overline{U^B(k)}$ for every $k<K$
-- statement:
--   Fix $n$ and an architecture $B$. Let $K$ be the least integer such that the Zariski closure of $U^B(K)$ in $SU(2^n)$ is all of $SU(2^n)$ (closure in the Zariski topology of $SU(2^n)$ regarded as an affine variety in $\mathbb R^{2^{2n+1}}$). Then for every $k<K$,
--
--   $$U^B(k+1)\not\subseteq\overline{U^B(k)}.$$
--
--   This strictness is the algebraic core of the first proof: each additional block leaves the Zariski closure of the previous ones until the closure is all of $SU(2^n)$.
--
--   Differences from the source:
--   - reading: 'Define K to be the minimal integer such that the Zariski closure of U^B(K) is SU(2^n)'; claim for ∀ k < K → K is a hypothesis IsLeast {k | zariskiClosure (U^B(k)) = SU(2^n)} K, and k < K; reason: IsLeast is the definition of K; when no U^B(k) is Zariski dense, K does not exist and the claim has no content
--   - encoding: Zariski closure in SU(2^n) ⊆ ℝ^{2^{2n+1}} → zariskiClosure A = {g ∈ SU(2^n) | every real polynomial in the real coordinates vanishing on A vanishes at g}; reason: this is the closure of A in the Zariski topology of the real variety SU(2^n); same sets
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section II, Eqs. (3)–(5), p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Section II (arXiv:2205.05668v1, p. 1). Let `K` be the least `k` such that the Zariski closure of
`U^B(k)` in `SU(2^n)` is all of `SU(2^n)`. Then `U^B(k+1) ⊈ closure(U^B(k))` for every `k < K`. -/
theorem sec2_not_subset_closure {n : ℕ} (B : Architecture n) (K : ℕ)
    (hK : IsLeast {k | zariskiClosure (UB B k) = SUset n} K) (k : ℕ) (hk : k < K) :
    ¬ UB B (k + 1) ⊆ zariskiClosure (UB B k) := by sorry

end QCircuitGrowth
