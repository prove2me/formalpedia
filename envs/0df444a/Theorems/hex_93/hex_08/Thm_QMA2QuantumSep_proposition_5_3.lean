-- Prove2me | Theorems.hex_93.hex_08.Thm_QMA2QuantumSep_proposition_5_3
-- name    : QMA2QuantumSep.proposition_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:17.707139+00:00
-- url     : https://prove2.me/theorems/9308801b-4a6a-58c1-85ca-900585ed6bad
-- title:
--   Proposition 5.3: a one-query QMA(2) verifier for $\mathsf{AES}_D$ with completeness $1$ and soundness $\le1/3$
-- statement:
--   For every $D\ge1$, $\mathsf{AES}_D$ has a one-query QMA(2) verifier with completeness $1$ and soundness at most $1/3$: a query verifier with two witness registers $\mathbb C^D$, $\mathbb C^D$ making one query to $U_P$ such that every $P\in Y_D$ has a product witness $\rho_1\otimes\rho_2$ accepted with probability $1$, and for every $P\in N_D$ every product witness is accepted with probability at most $1/3$.
--
--   Differences from the source:
--   - encoding: registers ℂ^D for any D → 1 ≤ D; reason: a 0-dimensional register has no state, so no verifier exists and AES_0 has no instances (Y_0 = N_0 = ∅); the condition only excludes this undefined case
--   - reading: witness registers of the one-query verifier (unspecified on p. 14; the proof sends 'a copy of a product state' and Corollary 6.2 says 'input dimension D') → two witness registers ℂ^D and ℂ^D; reason: the proof measures P on the product witness itself; Corollary 6.2 uses input dimension D
--   - encoding: QMA / QMA(2) verifier in the query model (footnote 4: efficiency ignored, only queries to U_P count) → QVerifier: witness register ⊗ workspace (oracle register ℂ²⊗ℂ^D⊗ℂ^D and ℂ^{W+1}, any W) started in a fixed basis state, unitaries V_0..V_q interleaved with q applications of U_P on the oracle register, projective accepting measurement; reason: querying another register is a swap inside the adjacent V_i; a fixed basis state is |0⟩ up to relabelling; a two-outcome POVM becomes projective after enlarging W (Naimark)
--   - encoding: witness states ρ (QMA) and product witnesses σ₁ ⊗ σ₂ (QMA(2)) → density matrices ρ (WildeQIT.IsDensityOperator) and Kronecker products ρ₁ ⊗ ρ₂ of density matrices; reason: the paper's witnesses are quantum states; mixed states are allowed, as in [Wat09]
--   - reading: Y_D defined from one fixed rank-one product projector ψ ⊗ ϕ (Definition 5.2) → the statement holds for every choice of unit vectors ψ, ϕ (yesAES ψ ϕ); reason: Y_D = {(U⊗V)(ψ⊗ϕ)(U⊗V)†} is the same set for every choice, since all rank-one product projectors are locally unitarily equivalent
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Proposition 5.3, p. 14

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Proposition 5.3 (arXiv:2609.02865v1, p. 14). `AES_D` has a one-query QMA(2) verifier with
completeness `1` and soundness at most `1/3`: a verifier with two witness registers `ℂ^D`, `ℂ^D` and
one query to `U_P` such that, for the fixed product projector `ψ ⊗ ϕ` defining `Y_D`, every
`P ∈ Y_D` has a product witness accepted with probability `1` and for every `P ∈ N_D` every product
witness is accepted with probability at most `1/3`. (The register `ℂ^D` is nonzero: `1 ≤ D`.) -/
theorem proposition_5_3 (D : ℕ) (hD : 1 ≤ D) :
    ∃ A : QMA2QueryVerifier D D D 1, ∀ ψ ϕ : Fin D → ℂ, IsUnitVec ψ → IsUnitVec ϕ →
      DecidesAES2 A ψ ϕ 1 (1 / 3) := by sorry

end QMA2QuantumSep
