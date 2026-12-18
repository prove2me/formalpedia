-- Prove2me | Theorems.hex_aa.hex_46.Thm_EPRPhase_lemma_4
-- name    : EPRPhase.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:46.379881+00:00
-- url     : https://prove2.me/theorems/aa46b997-0a14-5ff4-85fa-89b3eb80fc43
-- title:
--   Lemma 4 — logical Paulis $(O_u)_{--}=t^O_uO^{(L)}$ of a two-fold degenerate odd-size gadget
-- statement:
--   Lemma 4. Let $\tilde G=([\tilde n],\tilde E,\tilde w)$ be a positively weighted graph with $\tilde n$ odd and $K=aXX+bYY+cZZ$ such that the ground space of $H=H_K(\tilde G)$ has dimension exactly $2$. Let $B$ be the even-parity bit strings of length $\tilde n$ and $|\chi\rangle=\sum_{z\in B}\alpha_z|z\rangle$ the minimum energy eigenstate in the even parity sector (a unit eigenvector supported on $B$ whose eigenvalue is at most the energy of every unit vector supported on $B$). Let $|0^{(L)}\rangle=|\chi\rangle$, $|1^{(L)}\rangle=(\prod_iX_i)|\chi\rangle$ and $P_-$ the orthogonal projector onto the ground space. Then $|0^{(L)}\rangle,|1^{(L)}\rangle$ are orthonormal ground states, and for every $u\in[\tilde n]$: $P_-X_uP_-=t^X_uX^{(L)}$, $P_-Y_uP_-=t^Y_uY^{(L)}$, $P_-Z_uP_-=t^Z_uZ^{(L)}$, where $t^X_u=\sum_{z\in B}\alpha_z^*\alpha_{\bar z^{(u)}}$, $t^Y_u=\sum_{z\in B}\alpha_z^*(-1)^{z_u}\alpha_{\bar z^{(u)}}$, $t^Z_u=\sum_{z\in B}|\alpha_z|^2(-1)^{z_u}$, $\bar z^{(u)}$ is $z$ with every bit except bit $u$ flipped, and $O^{(L)}=\sum_{i,j}O_{ij}|i^{(L)}\rangle\langle j^{(L)}|$.
--
--   Differences from the source:
--   - encoding: positively weighted graph G̃ = ([ñ], Ẽ, w̃) → a finite set of pairs (u, v) with u < v and weights w > 0 on them; H_K(G̃) = Σ w_uv K_{u,v}; reason: each undirected edge once
--   - encoding: "|χ⟩ the minimum energy eigenstate in the even parity sector" → χ supported on even strings, ‖χ‖ = 1, Hχ = μχ, and μ ≤ energy of every unit vector supported on even strings; reason: literal reading of "minimum energy eigenstate" of the sector
--   - reading: "the two dimensional ground space … defined by |0^(L)⟩ = |χ⟩ and |1^(L)⟩ = (Π X_i)|χ⟩" (presupposed) → stated as a conclusion: the two vectors are orthonormal and lie in the ground space; reason: the lemma presupposes it; the brief asks to state it rather than assume it
--   - encoding: (O_u)_{−−} and O^(L) → P₋ O_u P₋ with P₋ the matrix of the orthogonal projector onto the ground space, and O^(L) = Σ O_ij |e_i⟩⟨e_j| on the full space; reason: definition of O_{−−} (§2.2, p. 10) and of the logical operator
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Lemma 4, p. 13

import Mathlib
import Definitions.hex_05.hex_f3.Def_SingleInteraction_energy
import Definitions.hex_7f.hex_fa.Def_SingleInteraction_Supplement_Linalg
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_38.hex_b2.Def_EPRPhase_Gadget

open Matrix SingleInteraction SingleInteraction.Supplement

namespace EPRPhase

/-- Lemma 4 (arXiv:2604.13026v1, Lemma 4, p. 13; proof in Appendix B, pp. 24–25). Let
`G̃ = ([ñ], Ẽ, w̃)` be a positively weighted graph with `ñ` odd and `K = aXX + bYY + cZZ` such that
the ground state of `H = H_K(G̃)` is exactly two-fold degenerate. Let `B` be the even-parity strings
and `|χ⟩ = Σ_{z∈B} α_z |z⟩` the minimum energy eigenstate in the even parity sector. Then for every
`u ∈ [ñ]`: `(X_u)₋₋ = t^X_u X^(L)`, `(Y_u)₋₋ = t^Y_u Y^(L)`, `(Z_u)₋₋ = t^Z_u Z^(L)`, with
`t^X_u = Σ_{z∈B} α*_z α_{z̄^(u)}`, `t^Y_u = Σ_{z∈B} α*_z (−1)^{z_u} α_{z̄^(u)}`,
`t^Z_u = Σ_{z∈B} |α_z|² (−1)^{z_u}`, where `O^(L)` is the Pauli `O` acting in the ground space with
`|0^(L)⟩ = |χ⟩` and `|1^(L)⟩ = (Π_i X_i)|χ⟩`.

**Formalization Note**
* The graph is a finite set `E` of pairs `(u, v)` with `u < v` (each undirected edge once) and weights
  `w e > 0` on its edges; `H = H_K(G̃) = Σ_{e∈E} w_e K_{e.1,e.2}` with `K = pauliTerm a b c`.
* "Exactly two-fold degenerate ground state": the eigenspace of the least eigenvalue
  (`groundSpace H`) has dimension `2`.
* "The minimum energy eigenstate in the even parity sector": `χ` is supported on `B`, has norm `1`,
  `Hχ = μχ`, and no unit vector supported on `B` has energy below `μ`. The coefficients `α_z` are the
  values `χ z`.
* `O₋₋ = P₋ O_u P₋` with `P₋ = groundProj H` the orthogonal projector onto the ground space, and
  `O^(L) = logicalOp O ![χ, (Π X_i)χ]`. The first conclusion states what the lemma presupposes:
  `|0^(L)⟩, |1^(L)⟩` are orthonormal ground states (so they span the two-dimensional ground space).
* `z̄^(u)` is `flipAllBut u z` (all bits of `z` flipped except bit `u`). -/
theorem lemma_4 (n : ℕ) (hn : Odd n) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (hw : ∀ e ∈ E, 0 < w e) (a b c : ℝ)
    (H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hH : H = graphHam (pauliTerm a b c) E w)
    (hdeg : Module.finrank ℂ (groundSpace H) = 2)
    (χ : (Fin n → Fin 2) → ℂ) (μ : ℝ)
    (hχB : ∀ z, ¬ EvenParity z → χ z = 0) (hχ1 : ‖WithLp.toLp 2 χ‖ = 1)
    (hχeig : H *ᵥ χ = (μ : ℂ) • χ)
    (hχmin : ∀ φ : (Fin n → Fin 2) → ℂ, (∀ z, ¬ EvenParity z → φ z = 0) →
      ‖WithLp.toLp 2 φ‖ = 1 → μ ≤ energy H (WithLp.toLp 2 φ))
    (u : Fin n) :
    (Orthonormal ℂ ![WithLp.toLp 2 χ, WithLp.toLp 2 (allX n *ᵥ χ)] ∧
      WithLp.toLp 2 χ ∈ groundSpace H ∧ WithLp.toLp 2 (allX n *ᵥ χ) ∈ groundSpace H) ∧
    groundProj H * onQubit pX u * groundProj H = tX χ u • logicalOp pX ![χ, allX n *ᵥ χ] ∧
    groundProj H * onQubit pY u * groundProj H = tY χ u • logicalOp pY ![χ, allX n *ᵥ χ] ∧
    groundProj H * onQubit pZ u * groundProj H = tZ χ u • logicalOp pZ ![χ, allX n *ᵥ χ] := by sorry

end EPRPhase
