-- Prove2me | Theorems.hex_ba.hex_12.Thm_BHPRindler_lemma_10
-- name    : BHPRindler.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:28.654708+00:00
-- url     : https://prove2.me/theorems/ba12b6c5-5206-579a-b880-1fee212c42e5
-- title:
--   Lemma 10 — decoupling from the environment yields a decoding channel
-- statement:
--   Let $V:A\to BB_c$ be an isometry and $N(X)=\operatorname{Tr}_{B_c}VXV^\dagger$ (finite dimensions). Let $W:\mathbb C^R\to\mathbb C^A$ have orthonormal columns (so $|R|\le|A|$), $|\Phi\rangle_{RA}=|R|^{-1/2}\sum_x|x\rangle_RW|x\rangle$ maximally entangled with the subspace $W\mathbb C^R$, and $|\psi\rangle_{RBB_c}=(I_R\otimes V)|\Phi\rangle_{RA}$. Then there is a channel $B$ from $B$ to $R'\cong R$ with
--   $$\|\Phi_{RR'}-(\mathrm{id}_R\otimes B\circ N)(\Phi_{RA})\|_1\le2\,\|\psi_{RB_c}-\Phi_R\otimes\psi_{B_c}\|_1^{1/2},$$
--   where $\Phi_R=\pi_R$ is the reduced state of $\Phi_{RA}$.
--
--   Differences from the source:
--   - reading: Hilbert spaces of Section 2 (dimension unstated) → finite index types (finite-dimensional systems); reason: Section 2 is read for finite dimensions: the converse uses Lemma 9 (Alicki–Fannes), stated for finite-dimensional systems, and the max of Theorem 5 is attained; declared in the plan
--   - encoding: Φ_RA maximally entangled with a subspace of A, |R| ≤ |A| → Φ_RA built from an isometry W : ℂ^R → ℂ^A (W†W = I), which forces |R| ≤ |A|; reason: a subspace of dimension |R| with an orthonormal basis is the range of such a W; same states
--   - encoding: Hilbert space R → nonempty finite index type r; reason: dim R ≥ 1 for Φ_RA to be a state
--   - encoding: quantum channels (completely positive trace-preserving maps) → Kraus families: WildeQIT.QChannel for the given finite-dimensional channels, the countable KrausChannel for encoders and decoders; reason: Choi–Kraus theorem: the same channels
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Lemma 10, p. 12

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Lemma 10** (arXiv:1007.0997v3, p. 12). Let `V : A → B B_c` be an isometric extension of the
channel `N(X) = Tr_{B_c}(V X V†)` (finite dimensions). Let `|Φ⟩_{RA}` be maximally entangled
between `R` and the `|R|`-dimensional subspace of `A` spanned by the orthonormal columns of
`W : ℂ^R → ℂ^A` (so `|R| ≤ |A|`), `|Φ⟩_{RA} = |R|^{-1/2} ∑_x |x⟩_R W|x⟩`, and
`|ψ⟩_{RBB_c} = (I_R ⊗ V)|Φ⟩_{RA}`. Then there is a decoding channel `B` from `B` to `R' ≅ R`
with `‖Φ_{RR'} − (id_R ⊗ B ∘ N)(Φ_{RA})‖₁ ≤ 2 ‖ψ_{RB_c} − Φ_R ⊗ ψ_{B_c}‖₁^{1/2}` (25), where
`Φ_R = π_R` is the reduced state of `Φ_{RA}`. -/
theorem lemma_10 {a b c r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r] [Nonempty r]
    (V : Matrix (b × c) a ℂ) (hV : Vᴴ * V = 1) (W : Matrix a r ℂ) (hW : Wᴴ * W = 1) :
    let Φ : r × a → ℂ := fun p => W p.2 p.1 / (Real.sqrt (Fintype.card r) : ℂ)
    let ψ : r × (b × c) → ℂ := fun p => ∑ x, V p.2 x * Φ (p.1, x)
    let ψRBc : Matrix (r × c) (r × c) ℂ :=
      fun p q => ∑ y, DepolGaussian.pureState ψ (p.1, (y, p.2)) (q.1, (y, q.2))
    ∃ B : WildeQIT.QChannel b r,
      DepolGaussian.traceNorm
          (maxEnt r -
            idTensor (fun X => B.apply (ZeroCapacityChannels.ptraceRight (V * X * Vᴴ)))
              (DepolGaussian.pureState Φ))
        ≤ 2 * DepolGaussian.traceNorm
            (ψRBc - maxMixed r ⊗ₖ ZeroCapacityChannels.ptraceLeft ψRBc) ^ (1 / 2 : ℝ) := by sorry

end BHPRindler
