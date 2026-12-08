-- Prove2me | Theorems.hex_db.hex_3b.Thm_ManyBodyChirality_theorem_2
-- name    : ManyBodyChirality.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:36.570967+00:00
-- url     : https://prove2.me/theorems/db3b5659-2fc5-5cb1-a277-53a64021ea5a
-- title:
--   Theorem 2 — LO-chirality of the $\mathbb Z_d^{(k)}$ stabilizer mixed state
-- statement:
--   Let $k$ be coprime to $d$ and let $\rho$ be the $\mathbb Z_d^{(k)}$ honeycomb stabilizer mixed state of Definition 5. Then $\rho$ is LO-chiral if and only if
--   $$\mathcal A_d^{(k)}\not\simeq\mathcal A_d^{(-k)} .$$
--   Here LO-chiral means: for every circuit depth $r$, gate range $s$ and ancilla dimension, on all sufficiently large tori no local operation $\sigma\mapsto\mathrm{Tr}_{\mathrm{anc}}[U(\sigma\otimes|0\rangle\langle0|)U^\dagger]$ built from such a circuit maps $\rho$ to its entrywise complex conjugate $\rho^*$.
--
--   Combined with Theorem 1, the state is LO-chiral exactly when $d$ is not of the form $\prod p_j^{m_j}$ or $2\prod p_j^{m_j}$ with all $p_j\equiv1\pmod4$; even $d$ are included.
--
--   Differences from the source:
--   - reading: a single many-body state $\rho$ is LO-chiral / LU-imaginary (Definitions 1, 4) → a property of the family $m\mapsto\rho_m$ of honeycomb tori: depth $r$, gate range $s$ and ancilla dimension are fixed first, and the condition holds on every torus beyond some size; reason: on a single finite lattice every unitary is a finite-depth circuit and $\rho$, $\rho^*$ have the same spectrum, so the notion only has content for a family; the negation is the existence of uniform $(r,s,D)$ with maps on arbitrarily large tori
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
--   - encoding: $O(1)$ ancilla qudits per site in a product state $|0\rangle$ (p. 32) → one ancilla of dimension $D+1$ per site, starting in $|0\rangle$, $D$ arbitrary; reason: a bounded number of ancilla qudits per site is one ancilla of bounded dimension; same LO maps
--   - generalization: qudits of dimension $d\ge 2$ → every $d\ge1$; reason: $d=1$ is the trivial one-dimensional case; the statement specializes to the paper's for $d\ge2$
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 20, Theorem 2

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit

open Matrix

namespace ManyBodyChirality

/-- **Theorem 2 (LO-chirality)** (arXiv:2606.20472v1, p. 20). For coprime `d` and `k`, the
`ℤ_d^{(k)}` honeycomb stabilizer mixed state of Definition 5 is LO-chiral if and only if
`A_d^{(k)} ≄ A_d^{(-k)}`. -/
theorem theorem_2 (d : ℕ) [NeZero d] (k : ℤ) (hk : Int.gcd k d = 1) :
    LOChiral d (rho d k) ↔ ¬ (Zkd d k).Iso (Zkd d (-k)) := by sorry

end ManyBodyChirality
