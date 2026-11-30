-- Prove2me | Theorems.hex_ac.hex_1d.Thm_SharpPauliEntanglement_Exact_entangled_tree_witness
-- name    : SharpPauliEntanglement.Exact.entangled_tree_witness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:48.605028+00:00
-- url     : https://prove2.me/theorems/ac1db6c3-9e76-5f84-bb39-823bc9c175e2
-- title:
--   Sharpness: an entangled commuting tree Hamiltonian above $z_\Delta$
-- statement:
--   Let $\Delta\ge2$, $J\ge0$ and $\beta\ge0$ with
--
--   $$\beta J>z_\Delta=\operatorname{arctanh}(t_\Delta).$$
--
--   Then there is a Pauli Hamiltonian $H=\sum_iJ_iP_i$ on finitely many qubits such that
--
--   1. every coefficient has magnitude $|J_i|=J$;
--   2. the term-overlap graph has maximum degree at most $\Delta$;
--   3. all terms commute pairwise;
--   4. the Gibbs state $\rho_\beta(H)=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$ is entangled, i.e. it is **not** a convex combination of tensor products of arbitrary single-qubit pure states.
--
--   This is the converse (sharpness) half of Theorem 1.1. The witness is the two-qubits-per-edge tree Hamiltonian of Eq. (4.1) on a finite complete rooted $(\Delta-1)$-ary tree, whose partially transposed Gibbs state has a negative expectation by Lemma 4.2.
-- source:
--   Bobak T. Kiani, Sharp universal death of entanglement threshold for Pauli Hamiltonians, STOC 2027 submission #159, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/159.pdf, pp. 18-20, Section 4 (Eq. (4.1), Lemmas 4.1-4.2, proof of sharpness in Theorem 1.1)

import Definitions.hex_d6.hex_26.Def_SharpPauliEntanglement_Exact_Polymers

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SharpPauliEntanglement.Exact

/-- Kiani, pp. 18-20, sharpness half of Theorem 1.1: above the threshold some commuting
Pauli Hamiltonian with all coefficient magnitudes J and overlap degree at most Δ has an
entangled (not fully separable) Gibbs state. -/
theorem entangled_tree_witness (Δ : ℕ) (hΔ : 2 ≤ Δ) (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hz : criticalZ Δ < β * J) :
    ∃ (n m : ℕ) (H : PauliHamiltonian (Fin n) (Fin m)),
      (∀ i, |H.coeff i| = J) ∧ DegreeBound (overlapGraph H) Δ ∧
      (∀ i j, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) ∧
      ¬ FullySeparable (gibbs (hamiltonian H) β) := by sorry

end SharpPauliEntanglement.Exact
