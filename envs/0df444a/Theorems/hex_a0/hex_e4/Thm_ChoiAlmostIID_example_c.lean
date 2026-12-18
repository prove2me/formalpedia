-- Prove2me | Theorems.hex_a0.hex_e4.Thm_ChoiAlmostIID_example_c
-- name    : ChoiAlmostIID.example_c
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:43.117964+00:00
-- url     : https://prove2.me/theorems/a0e40877-5db0-5c73-ae20-b0840b12c7da
-- title:
--   Example (c) (Section 3.2), Eq. (64) — $K(\cdot)K^\dagger$ with $K=(W\otimes V-V\otimes W)/\sqrt2$ is $(2\ 1)$-Choi-almost-iid along $V(\cdot)V^\dagger$
-- statement:
--   Let $A\simeq\mathbb C^2$, $E\simeq\mathbb C^2$, and let $V,W:A\to A\otimes E$ be the isometries $V|\psi\rangle=|\psi\rangle|0\rangle$, $W|\psi\rangle=|\psi\rangle|1\rangle$. With $K=\frac1{\sqrt2}(W\otimes V-V\otimes W):A^2\to(A\otimes E)^2$, the channel $K(\cdot)K^\dagger$ is $(2\ 1)$-Choi-almost-iid along $V(\cdot)V^\dagger$.
--
--   Differences from the source:
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: A, E ~ C^2; (A tensor E)^2 with sites ordered (AE)_1 (AE)_2 → A = E = Fin 2 with the standard basis; the output of K indexed by Fin 2 -> Fin 2 x Fin 2, site 0 first; reason: a choice of basis; same channel
-- source:
--   arXiv:2610.00442v1, Example (c) (Section 3.2), p. 14

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Example (c) (Section 3.2), Eq. (64), p. 14 (coherent superposition of defects): with
`A = E = ℂ²`, `V|ψ⟩ = |ψ⟩|0⟩`, `W|ψ⟩ = |ψ⟩|1⟩` and `K = (1/√2)(W ⊗ V − V ⊗ W) : A² → (A ⊗ E)²`, the
channel `K(·)K†` is `(2 1)`-Choi-almost-iid along `V(·)V†`. -/
theorem example_c : IsChoiAlmostIID 2 1 (adMap exV) (adMap exK) := by sorry

end ChoiAlmostIID
