-- Prove2me | Theorems.hex_98.hex_6e.Thm_ManyBodyChirality_theorem_5
-- name    : ManyBodyChirality.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:33.93765+00:00
-- url     : https://prove2.me/theorems/986ebeea-5a73-52ba-86b1-f017edf31436
-- title:
--   Theorem 5 — LU-imaginarity of the $\mathbb Z_d^{(k)}$ state for $d>2$
-- statement:
--   Let $d>2$ and let $k$ be coprime to $d$. The $\mathbb Z_d^{(k)}$ honeycomb stabilizer mixed state is LU-imaginary: for every circuit depth $r$ and gate range $s$, on all sufficiently large tori and for every depth-$r$ range-$s$ circuit $U$, the state $\sigma=U\rho U^\dagger$ is not real, $\sigma^*\neq\sigma$.
--
--   The complex phases of these states cannot be removed by any local change of basis, even when the state is not LO-chiral.
--
--   Differences from the source:
--   - reading: a single many-body state $\rho$ is LO-chiral / LU-imaginary (Definitions 1, 4) → a property of the family $m\mapsto\rho_m$ of honeycomb tori: depth $r$, gate range $s$ and ancilla dimension are fixed first, and the condition holds on every torus beyond some size; reason: on a single finite lattice every unitary is a finite-depth circuit and $\rho$, $\rho^*$ have the same spectrum, so the notion only has content for a family; the negation is the existence of uniform $(r,s,D)$ with maps on arbitrarily large tori
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
--   - encoding: $\sigma=U\rho U^\dagger$ real 'in some tensor product basis' (Definition 11) → $\sigma$ real in the computational product basis; reason: a product change of basis is one extra layer of single-site gates, absorbed into $U$
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 56, Theorem 5

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit

open Matrix

namespace ManyBodyChirality

/-- **Theorem 5** (arXiv:2606.20472v1, p. 56). For `d > 2` and `k` coprime to `d`, the `ℤ_d^{(k)}`
honeycomb stabilizer mixed state is LU-imaginary. -/
theorem theorem_5 (d : ℕ) [NeZero d] (hd : 2 < d) (k : ℤ) (hk : Int.gcd k d = 1) :
    LUImaginary d (rho d k) := by sorry

end ManyBodyChirality
