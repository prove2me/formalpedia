-- Prove2me | Theorems.hex_b7.hex_9c.Thm_RedundancyFreeHam_term_removal_monotone
-- name    : RedundancyFreeHam.term_removal_monotone
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:54.334967+00:00
-- url     : https://prove2.me/theorems/b79c6d5d-1ad9-5017-8316-9485eccd3ec6
-- title:
--   Term-removal monotonicity: removing a redundancy-free term cannot increase $\mathrm{Tr}\,e^{H}$
-- statement:
--   Let $O_1,\dots,O_m$ be Hermitian operators on a finite-dimensional space with $\|O_i\|\le1$ that form a redundancy-free family: the trace of every product of the $O_i$ in which some index occurs an odd number of times vanishes. Let $J_i$ be real couplings, fix an index $k$, and put $Q=\sum_{i\ne k}J_iO_i$. Then for every real $x$
--
--   $$\operatorname{Tr}e^{Q}\le\operatorname{Tr}e^{Q+xO_k}.$$
--
--   In words, removing a term from a redundancy-free Hamiltonian cannot increase its partition function; applied one term at a time this gives the commuting lower bound (39) of the NP-hardness proof.
--
--   Differences from the source:
--   - reading: a redundancy-free Hamiltonian (terms with ‖O_i‖ ≤ 1) → Hermitian O_i with ‖O_i‖ ≤ 1; reason: a Hamiltonian's terms are Hermitian, which makes Tr e^{Q+xP} real
-- source:
--   arXiv:2610.03697v1, Term-removal monotonicity (Section IV F 2), p. 14 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section IV F 2, p. 14)

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix

namespace RedundancyFreeHam

/-- **Term-removal monotonicity** (arXiv:2610.03697v1, Section IV F 2, p. 14). Let `O_i` be
Hermitian operators with `‖O_i‖ ≤ 1` forming a redundancy-free family, `J` real couplings and `k`
an index. Removing the term `O_k` cannot increase the partition function: for every real `x`,
`Tr exp(Σ_{i ≠ k} J_i O_i) ≤ Tr exp(Σ_{i ≠ k} J_i O_i + x O_k)`. -/
theorem term_removal_monotone {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (O : ι → Matrix κ κ ℂ) (hHerm : ∀ i, (O i).IsHermitian)
    (hNorm : ∀ i, opNorm (O i) ≤ 1) (hRF : IsRedundancyFree O) (J : ι → ℝ) (k : ι) (x : ℝ) :
    (NormedSpace.exp (∑ i ∈ Finset.univ.erase k, (J i : ℂ) • O i)).trace.re ≤
      (NormedSpace.exp (∑ i ∈ Finset.univ.erase k, (J i : ℂ) • O i + (x : ℂ) • O k)).trace.re := by sorry

end RedundancyFreeHam
