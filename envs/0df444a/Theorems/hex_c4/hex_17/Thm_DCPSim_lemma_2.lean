-- Prove2me | Theorems.hex_c4.hex_17.Thm_DCPSim_lemma_2
-- name    : DCPSim.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:33.51148+00:00
-- url     : https://prove2.me/theorems/c4178077-5af3-56d9-835a-46932701bc27
-- title:
--   Lemma 2 — supports in $\mathrm{Fix}(G)$ are unions of $X(G)$-cosets with constant modulus
-- statement:
--   Let $G\le D_n$ and $\psi\in\mathrm{Fix}(G)$. Then $\operatorname{supp}\psi$ is a (disjoint) union of cosets of $X(G)$ and the amplitudes have equal magnitude within each coset: for $x\in\operatorname{supp}\psi$ and $v\in X(G)$, $x+v\in\operatorname{supp}\psi$ and $|\psi(x+v)|=|\psi(x)|$. Equivalently, if $\psi\ne0$, $\psi=\sum_{j=1}^ka_j\sum_{v\in X(G)}b_{j,v}|x_j+v\rangle$ (4.40) with $k\ge1$, $a_j\ne0$, representatives $x_j$ of distinct cosets and $|b_{j,v}|=1$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
--   - reading: |ψ⟩ ∈ Fix(G), a state (nonzero, as everywhere in the paper; the proof of Theorem 3 applies Lemma 2 to a nonzero |ψ_j⟩ and calls its support a nonempty union) → the support clause for every vector ψ ∈ Fix(G), the form (4.40) for every ψ ≠ 0; reason: every state is a nonzero vector and (4.40) is invariant under rescaling, so the Lean specializes to the source on every state; the zero vector, which is not a state, has no expression (4.40) with k ≥ 1
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma 2, p. 11

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

open Classical in
/-- arXiv:2610.06811v1, Lemma 2, p. 11. Let `G ≤ D_n` and `ψ ∈ Fix(G)`. Then `supp ψ` is a
(disjoint) union of cosets of `X(G)` and the amplitudes have equal magnitude within each coset.
Equivalently, if `ψ ≠ 0`, `ψ = ∑_{j=1}^k a_j ∑_{v ∈ X(G)} b_{j,v}|x_j + v⟩` (4.40) for some `k ≥ 1`,
`a_j ∈ ℂ ∖ {0}`, representatives `x_j` of distinct cosets and `|b_{j,v}| = 1`. -/
theorem lemma_2 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (ψ : Bits n → ℂ)
    (hψ : ψ ∈ FixG G) :
    (∀ x ∈ supp ψ, ∀ v ∈ XG G, x + v ∈ supp ψ ∧ ‖ψ (x + v)‖ = ‖ψ x‖) ∧
    (ψ ≠ 0 → ∃ (k : ℕ) (a : Fin k → ℂ) (xs : Fin k → Bits n) (b : Fin k → Bits n → ℂ),
      1 ≤ k ∧ (∀ j, a j ≠ 0) ∧ (∀ j j', j ≠ j' → xs j - xs j' ∉ XG G) ∧
      (∀ j v, ‖b j v‖ = 1) ∧
      ψ = ∑ j, a j • ∑ v ∈ Finset.univ.filter (· ∈ XG G), b j v • ket (xs j + v)) := by sorry

end DCPSim
