-- Prove2me | Theorems.hex_7b.hex_f0.Thm_BeyondKappaQLS_proposition_13
-- name    : BeyondKappaQLS.proposition_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:33.233702+00:00
-- url     : https://prove2.me/theorems/7bf0764c-3a69-51c0-87ad-6068216dc281
-- title:
--   Proposition 13 (Dirichlet filtering $D_d(W)$ by a linear combination of unitaries)
-- statement:
--   Let the isometries $G_0,G_1$ be given as $G_j=U_j(|0\rangle\otimes I)$ with unitaries $U_j$ on $\mathbb C^h$. More generally, $G_j$ is $U_j$ restricted to the span of a set $S_j$ of basis states, so $G_jG_j^\dagger=U_jP_{S_j}U_j^\dagger$. They define $W=(2G_0G_0^\dagger-I)(I-2G_1G_1^\dagger)$. Let $d=2m+1$. Then there are:
--   - a unit index state $\psi$ (the paper's $\mathrm{PREP}|0\rangle$), and
--   - a query circuit on an index register $\otimes\,\mathbb C^h$ with unitary fixed gates, independent of $U_0,U_1$, making exactly $m$ queries to each of $G_1$ and $G_1^\dagger$ and at most $2m$ queries to each of $G_0$ and $G_0^\dagger$,
--
--   such that for all unitaries $U_0,U_1$ the circuit $C$ block encodes $D_d(W)$ with normalization factor $1$: $(\langle\psi|\otimes I)\,C\,(|\psi\rangle\otimes I)=D_d(W)$.
--
--   Differences from the source:
--   - reading: isometries G₀, G₁; a query to G_j (G_j†) → G_j = U_j restricted to a coordinate subspace S_j, U_j unitary; a query = one uncontrolled application of U_j (U_j†); reason: the model of the proof (p. 35: G_j = U_j(|0⟩ ⊗ I), only the reflection about |0⟩ is controlled)
--   - generalization: G_j = U_j(|0⟩ ⊗ I) (ancilla in |0⟩) → any coordinate subspace S_j of the basis states; reason: |0⟩ ⊗ I is the subspace of basis states with ancilla 0; the statement specializes to it
--   - reading: can be block encoded with normalization factor 1 → ∃ unit ψ and a circuit C with (⟨ψ| ⊗ I) C (|ψ⟩ ⊗ I) = D_d(W) for all U₀, U₁; reason: the paper's PREP, SEL construction (115) with Σ_k 1/d = 1; ψ = PREP|0⟩ for some unitary PREP
--   - encoding: D_d(W) = (1/d) Σ_{k=−m}^{m} W^k → matrix powers with W^{−k} = (W⁻¹)^k; reason: W is unitary, so W⁻¹ = W†
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Proposition 13, p. 34

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD
import Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet
import Definitions.hex_ae.hex_92.Def_BeyondKappaQLS_LCU

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Proposition 13** (Dirichlet filtering by linear combination of unitaries,
arXiv:2607.07691v2, p. 34). Let the isometries `G₀`, `G₁` be given as unitaries `U₀`, `U₁` on
`ℂ^h` restricted to coordinate subspaces `S₀`, `S₁` (so `G_jG_j† = U_j P_{S_j} U_j†`), defining
`W = (2G₀G₀† − I)(I − 2G₁G₁†)`, and let `d = 2m + 1`. Then there is a query circuit, independent
of `U₀`, `U₁`, on an index register tensored with `ℂ^h`, together with a unit index state `ψ`
(the paper's `PREP|0⟩`), that makes exactly `m` queries to each of `G₁` and `G₁†` and at most `2m`
queries to each of `G₀` and `G₀†`, and block encodes `D_d(W)` with normalization factor `1`:
`(⟨ψ| ⊗ I) C (|ψ⟩ ⊗ I) = D_d(W)` for all unitaries `U₀`, `U₁`. -/
theorem proposition_13 (h : Type) [Fintype h] [DecidableEq h] (S₀ S₁ : Finset h) (m : ℕ) :
    ∃ (k : ℕ) (ψ : Fin k → ℂ) (steps : List (LStep (Fin k) h)),
      vnorm ψ = 1 ∧
      (∀ s ∈ steps, ∀ V, s = LStep.gate V → V ∈ unitaryGroup (Fin k × h) ℂ) ∧
      numCalls steps 1 false = m ∧ numCalls steps 1 true = m ∧
      numCalls steps 0 false ≤ 2 * m ∧ numCalls steps 0 true ≤ 2 * m ∧
      ∀ U₀ U₁ : Matrix h h ℂ, U₀ ∈ unitaryGroup h ℂ → U₁ ∈ unitaryGroup h ℂ →
        blockOf ψ (evalLSteps steps ![U₀, U₁]) =
          dirichletOp m (walkOp (isoProj U₀ S₀) (isoProj U₁ S₁)) := by sorry

end BeyondKappaQLS
