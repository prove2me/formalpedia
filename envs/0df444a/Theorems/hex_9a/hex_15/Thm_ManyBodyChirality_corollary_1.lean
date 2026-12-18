-- Prove2me | Theorems.hex_9a.hex_15.Thm_ManyBodyChirality_corollary_1
-- name    : ManyBodyChirality.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:33.625522+00:00
-- url     : https://prove2.me/theorems/9a157e69-14fb-5cd6-85ca-519929ada2c2
-- title:
--   Corollary 1 — canonical purification does not detect LO-chirality
-- statement:
--   Let $\rho$ be the $\mathbb Z_d^{(1)}$ honeycomb stabilizer mixed state and suppose it is LO-chiral. Then
--   $$\rho\not\simeq\rho^*,\qquad |\sqrt\rho\rangle\simeq|\sqrt{\rho^*}\rangle :$$
--   1. there is no two-way LO equivalence between the families $\rho$ and $\rho^*$;
--   2. for some depth $r$ and range $s$, on every torus a depth-$r$ range-$s$ circuit on the doubled lattice (the second layer co-located with the first) maps the canonical purification $|\Psi_\rho\rangle$ exactly to $|\Psi_{\rho^*}\rangle$.
--
--   Classifying mixed-state phases by the phases of their canonical purifications is therefore insufficient.
--
--   Differences from the source:
--   - reading: a single many-body state $\rho$ is LO-chiral / LU-imaginary (Definitions 1, 4) → a property of the family $m\mapsto\rho_m$ of honeycomb tori: depth $r$, gate range $s$ and ancilla dimension are fixed first, and the condition holds on every torus beyond some size; reason: on a single finite lattice every unitary is a finite-depth circuit and $\rho$, $\rho^*$ have the same spectrum, so the notion only has content for a family; the negation is the existence of uniform $(r,s,D)$ with maps on arbitrarily large tori
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
--   - reading: $\rho\not\simeq\rho^*$ for mixed states → no two-way LO equivalence of the families (uniform depth, range and ancilla dimension on arbitrarily large tori); reason: the mixed-state equivalence of p. 7
--   - reading: $|\sqrt\rho\rangle\simeq|\sqrt{\rho^*}\rangle$ (same pure-state phase) → a finite-depth local circuit on the doubled lattice maps one canonical purification exactly onto the other on every torus; reason: eq. (9): the layer SWAP is such a circuit
--   - generalization: qudits of dimension $d\ge 2$ → every $d\ge1$; reason: $d=1$ is the trivial one-dimensional case; the statement specializes to the paper's for $d\ge2$
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 7, Corollary 1, eqs. (8)–(10)

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit
import Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification

open Matrix

namespace ManyBodyChirality

/-- **Corollary 1 (Purification is not sufficient)** (arXiv:2606.20472v1, p. 7, eq. (10)). If the
`ℤ_d^{(1)}` mixed state `ρ` is LO-chiral, then `ρ ≄ ρ*` (there is no two-way LO equivalence between
the families `ρ` and `ρ*`), while the canonical purifications are related by a finite-depth
circuit on the doubled lattice: `|√ρ⟩ ≃ |√ρ*⟩`. The doubled lattice has the sites `(v, layer)`,
the second layer co-located with the first (distance `hdist` of the underlying vertices). -/
theorem corollary_1 (d : ℕ) [NeZero d] (hchiral : LOChiral d (rho d 1)) :
    ¬ LOEquiv d (rho d 1) (fun m => conjM (rho d 1 m)) ∧
    ∃ r s : ℕ, ∀ m : ℕ, ∃ U : Matrix (Vert m × Bool → ZMod d) (Vert m × Bool → ZMod d) ℂ,
      IsCircuit (fun x y : Vert m × Bool => hdist x.1 y.1) r s U ∧
      U *ᵥ canonPurif (rho d 1 m) = canonPurif (conjM (rho d 1 m)) := by sorry

end ManyBodyChirality
