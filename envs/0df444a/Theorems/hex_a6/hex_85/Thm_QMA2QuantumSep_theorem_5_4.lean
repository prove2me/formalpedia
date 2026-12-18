-- Prove2me | Theorems.hex_a6.hex_85.Thm_QMA2QuantumSep_theorem_5_4
-- name    : QMA2QuantumSep.theorem_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:26.414831+00:00
-- url     : https://prove2.me/theorems/a6857802-031c-5442-92d5-95cd8cf605fe
-- title:
--   Theorem 5.4: a QMA verifier deciding $\mathsf{AES}_D$ with $m$ witness qubits and $q$ queries has $q^2(m+1)=\Omega(\sqrt D)$
-- statement:
--   Fix constants $0\le s<c\le1$. There are $C>0$ and $D_0$, depending only on $(c,s)$, such that for every $D\ge D_0$, every $m,q\in\mathbb N$ and every QMA query verifier (any workspace) that decides $\mathsf{AES}_D$ with completeness $c$ and soundness $s$, using an $m$-qubit witness and $q$ queries to $U_P$:
--   $$q^2(m+1)\ \ge\ C\sqrt D,\qquad\text{i.e. } q^2(m+1)=\Omega(\sqrt D).$$
--
--   Differences from the source:
--   - encoding: Ω_{c,s}(·) as D → ∞ → ∃ C > 0, ∃ D₀, ∀ D ≥ D₀, … ≥ C·(·), with C, D₀ chosen after (c,s) and before D, uniformly over everything else; reason: the standard meaning of Ω with the hidden constant depending only on the fixed constants; a D₀ is needed (N_D = ∅ for D < 16)
--   - encoding: QMA / QMA(2) verifier in the query model (footnote 4: efficiency ignored, only queries to U_P count) → QVerifier: witness register ⊗ workspace (oracle register ℂ²⊗ℂ^D⊗ℂ^D and ℂ^{W+1}, any W) started in a fixed basis state, unitaries V_0..V_q interleaved with q applications of U_P on the oracle register, projective accepting measurement; reason: querying another register is a swap inside the adjacent V_i; a fixed basis state is |0⟩ up to relabelling; a two-outcome POVM becomes projective after enlarging W (Naimark)
--   - encoding: witness states ρ (QMA) and product witnesses σ₁ ⊗ σ₂ (QMA(2)) → density matrices ρ (WildeQIT.IsDensityOperator) and Kronecker products ρ₁ ⊗ ρ₂ of density matrices; reason: the paper's witnesses are quantum states; mixed states are allowed, as in [Wat09]
--   - reading: Y_D defined from one fixed rank-one product projector ψ ⊗ ϕ (Definition 5.2) → the statement holds for every choice of unit vectors ψ, ϕ (yesAES ψ ϕ); reason: Y_D = {(U⊗V)(ψ⊗ϕ)(U⊗V)†} is the same set for every choice, since all rank-one product projectors are locally unitarily equivalent
--   - encoding: Π⁻_{d_j} embedded into ℂ^D ⊗ ℂ^D by 'fixed such embeddings' (p. 14) → padOp: Π⁻_{d_j} placed on the first d_j² coordinates of ℂ^D on each side, 0 elsewhere; reason: a fixed local isometric embedding, as p. 14 prescribes; N_D is closed under local unitaries, so the choice does not change N_D
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Theorem 5.4, p. 15

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Theorem 5.4 (arXiv:2609.02865v1, p. 15). Fix constants `0 ≤ s < c ≤ 1`. Suppose a QMA verifier
decides `AES_D` with completeness `c` and soundness `s`, using an `m`-qubit witness and `q` queries
to `U_P`. Then `q²(m + 1) = Ω(√D)`.

`Ω` is explicit: there are `C > 0` and `D₀`, depending only on `(c, s)`, such that for every
`D ≥ D₀`, every `m, q`, every choice of the fixed product projector `ψ ⊗ ϕ` and every query verifier
(any workspace) deciding `AES_D` with completeness `c` and soundness `s`, `C √D ≤ q² (m + 1)`. -/
theorem theorem_5_4 (c s : ℝ) (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ m q : ℕ, ∀ ψ ϕ : Fin D → ℂ,
      IsUnitVec ψ → IsUnitVec ϕ → ∀ A : QMAQueryVerifier D m q, DecidesAES A ψ ϕ c s →
        C * Real.sqrt D ≤ (q : ℝ) ^ 2 * ((m : ℝ) + 1) := by sorry

end QMA2QuantumSep
