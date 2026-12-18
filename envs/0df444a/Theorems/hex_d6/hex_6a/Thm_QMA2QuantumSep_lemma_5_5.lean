-- Prove2me | Theorems.hex_d6.hex_6a.Thm_QMA2QuantumSep_lemma_5_5
-- name    : QMA2QuantumSep.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:13.677695+00:00
-- url     : https://prove2.me/theorems/d66a8ad2-84c0-5c3d-8e73-906a5c9c0f2a
-- title:
--   Lemma 5.5 (trace power method): $\operatorname{tr}(M_P^\ell)$ is a polynomial of degree $\le2q\ell$ with $\lambda(P)^\ell\le\operatorname{tr}(M_P^\ell)\le2^m\lambda(P)^\ell$
-- statement:
--   Fix a QMA query verifier $V$ with an $m$-qubit witness and $q$ queries to $U_P$ (any workspace), with acceptance operator $M_P$ and $\lambda(P)=\lambda_{\max}(M_P)$. For every positive integer $\ell$ the function $H_\ell(P)=\operatorname{tr}(M_P^\ell)$ is a real polynomial of degree at most $2q\ell$ in the entries of $P$: there is a polynomial $F$ in the entries of $P$ of total degree $\le2q\ell$ with $F(P)=H_\ell(P)\in\mathbb R$ for every orthogonal projector $P$ on $\mathbb C^D\otimes\mathbb C^D$. Moreover $\lambda(P)^\ell\le H_\ell(P)\le2^m\lambda(P)^\ell$ for every such $P$.
--
--   Differences from the source:
--   - encoding: 'H_ℓ is a real polynomial of degree at most 2qℓ in the entries of P' (P a projector specifying U_P) → ∃ F ∈ ℂ[entries of P], totalDegree F ≤ 2qℓ, F(P) = tr(M_P^ℓ) and Im tr(M_P^ℓ) = 0 for every Hermitian idempotent P; reason: H_ℓ is only evaluated at projectors; conjugated entries of a Hermitian P are entries, so no conjugates are needed
--   - encoding: λ(P) = λ_max(M_P) → maxAccept: supremum of Re⟨v|M_P|v⟩ over unit v; reason: M_P is Hermitian, so the Rayleigh supremum is its largest eigenvalue
--   - encoding: QMA / QMA(2) verifier in the query model (footnote 4: efficiency ignored, only queries to U_P count) → QVerifier: witness register ⊗ workspace (oracle register ℂ²⊗ℂ^D⊗ℂ^D and ℂ^{W+1}, any W) started in a fixed basis state, unitaries V_0..V_q interleaved with q applications of U_P on the oracle register, projective accepting measurement; reason: querying another register is a swap inside the adjacent V_i; a fixed basis state is |0⟩ up to relabelling; a two-outcome POVM becomes projective after enlarging W (Naimark)
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Lemma 5.5, p. 15

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Lemma 5.5 (trace power method, arXiv:2609.02865v1, p. 15). Fix a QMA query verifier `V` with an
`m`-qubit witness and `q` queries to `U_P`, with acceptance operator `M_P` and `λ(P) = λ_max(M_P)`.
For every positive integer `ℓ`, the function `H_ℓ(P) = tr(M_P^ℓ)` is a real polynomial of degree at
most `2qℓ` in the entries of `P`, and `λ(P)^ℓ ≤ H_ℓ(P) ≤ 2^m λ(P)^ℓ`.

Here `P` ranges over the orthogonal projectors on `ℂ^D ⊗ ℂ^D` (the operators specifying an oracle
`U_P`); "a real polynomial of degree at most `2qℓ` in the entries of `P`" is a polynomial `F` in the
entries `P_{(a,b),(a',b')}` of total degree `≤ 2qℓ` that agrees with `H_ℓ` on every such `P`, where
`H_ℓ(P)` is real. -/
theorem lemma_5_5 {D m q : ℕ} (A : QMAQueryVerifier D m q) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ F : MvPolynomial ((Fin D × Fin D) × (Fin D × Fin D)) ℂ, F.totalDegree ≤ 2 * q * ℓ ∧
      ∀ P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, P.IsHermitian → P * P = P →
        MvPolynomial.eval (fun e => P e.1 e.2) F = ((A.acceptOp P) ^ ℓ).trace ∧
        ((A.acceptOp P) ^ ℓ).trace.im = 0 ∧
        A.maxAccept P ^ ℓ ≤ ((A.acceptOp P) ^ ℓ).trace.re ∧
        ((A.acceptOp P) ^ ℓ).trace.re ≤ 2 ^ m * A.maxAccept P ^ ℓ := by sorry

end QMA2QuantumSep
