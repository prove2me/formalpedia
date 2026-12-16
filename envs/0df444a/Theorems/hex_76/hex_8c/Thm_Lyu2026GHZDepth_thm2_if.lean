-- Prove2me | Theorems.hex_76.hex_8c.Thm_Lyu2026GHZDepth_thm2_if
-- name    : Lyu2026GHZDepth.thm2_if
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-16T11:56:10.379408+00:00
-- url     : https://prove2.me/theorems/768c0299-2d15-50b5-a41f-339e962fc0cd
-- title:
--   Theorem 2, if half: a solution of the exponential-cone program gives a k-producible decomposition
-- statement:
--   This is the "if" half of Theorem 2 (single-coherence X states) of Lyu (2026).
--
--   Let $N\ge 2$ and $1\le k<N$, and let $\sigma$ be an $N$-qubit density matrix (positive semidefinite, trace one) that is a *single-coherence X state*: in the computational basis its only nonzero off-diagonal entries are $c=\sigma(0^N,1^N)$ and $\bar c=\sigma(1^N,0^N)$. Write $p(z)=\sigma(z,z)$ for its populations. Let $\mathcal P_k$ be the set of partitions $\pi$ of the qubits into at least two blocks, each of at most $k$ qubits. For $\pi\in\mathcal P_k$ and a tilt $s_\pi=(s_{\pi,B})_{B\in\pi}$ put
--
--   $$\mu_\pi(z)=\begin{cases} e^{\,s_\pi\cdot t_\pi(z)}, & z \text{ constant on every block of } \pi,\\ 0, & \text{otherwise,}\end{cases}$$
--
--   where $t_\pi(z)_B=+1$ if $z$ is $0$ on block $B$ and $-1$ if it is $1$. Suppose there are weights $c_\pi\ge 0$ and tilts $s_\pi$ with
--
--   1. $\sum_{\pi\in\mathcal P_k} c_\pi = |c|$, and
--   2. $\sum_{\pi\in\mathcal P_k} c_\pi\,\mu_\pi(z)\le p(z)$ for every string $z\in\{0,1\}^N$.
--
--   Then $\sigma$ is $k$-producible, i.e. a finite convex mixture of pure states, each a product over a partition whose blocks have at most $k$ qubits.
--
--   Together with the converse ("only if") half, this gives the exact exponential-cone criterion of Theorem 2 for the entanglement depth of single-coherence X states.
--
--   **Formalization Note** Weights and tilts are given for all partitions; only the $k$-partitions enter the sums. Tilts are functions on blocks, read on the blocks of $\pi$ (`muTilt`), and positive semidefiniteness uses `ComplexOrder`.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Supplemental Material Sec. S4 (General criterion), Theorem 2 (restated), proof of the "if" direction, Eqs. (S7) and (S9)

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

open Classical ComplexOrder in
theorem thm2_if {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ)
    {c : QPartition N → ℝ} {s : QPartition N → Finset (Fin N) → ℝ} (hc0 : ∀ π, 0 ≤ c π)
    (hcs : ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖)
    (hpop : ∀ z : Str N,
      ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re) :
    IsKProducible k σ := by
  sorry

end Lyu2026GHZDepth
