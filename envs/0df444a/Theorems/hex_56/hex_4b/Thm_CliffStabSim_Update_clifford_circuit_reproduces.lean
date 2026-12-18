-- Prove2me | Theorems.hex_56.hex_4b.Thm_CliffStabSim_Update_clifford_circuit_reproduces
-- name    : CliffStabSim.Update.clifford_circuit_reproduces
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:31.3627+00:00
-- url     : https://prove2.me/theorems/564b8303-1353-5fad-9b79-4a5a53ebf88b
-- title:
--   Main result (Sec. I A, Algorithm 1) — Pauli-proxy measurements reproduce the noisy protocol's outcome distribution
-- statement:
--   Let $G_1,\dots,G_n$ with their factorizations be an admissible set (Definition 2) uniquely stabilizing the normalized state $\psi_0$.
--
--   1. For every valid set of Pauli proxies $\hat P_{G_1},\dots,\hat P_{G_n}$ and every normalized Pauli-stabilizer state $\varphi_0$ stabilized by the proxies, and for every protocol, i.e. every finite sequence of Pauli-or-hook data errors and noisy protocol measurements (effectively measured operators $M_k$ of generators $G_{j_k}$, Eq. (127)):
--      - every outcome sequence $(m_1,m_2,\dots)$ has the same probability in the noisy protocol on $\psi_0$ as in Algorithm 1, which accumulates the errors $E$ and measures the Pauli-proxy versions $D_{M_k}\hat P_{G_{j_k}}$, $D_{M_k}=E^\dagger M_kEG_{j_k}^\dagger$, in sequence on $\varphi_0$;
--      - every such Pauli-proxy measured operator is a Hermitian Pauli operator, so Algorithm 1 is a sequence of Pauli measurements on a Pauli-stabilizer state, i.e. a Clifford circuit.
--   2. If the generators are chosen as primary generators and independent elements of $B_{\mathrm{init}}$, such proxies and such a state $\varphi_0$ exist.
--
--   Hence the noisy non-Clifford protocol is exactly simulated by a single Clifford circuit.
--
--   Differences from the source:
--   - encoding: 'measurement probabilities' / 'the same probability distribution' of the outcome sequence → for every list of outcomes, equality of the squared norms of the unnormalized sequential projections (`noisyAmp`, `proxyAmp`); reason: Born rule for sequential projective measurements interleaved with unitary errors
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - reading: Algorithm 1 step 2: 'Replace each U_i by its valid Pauli proxy P̂_{U_i}' (factor level) → measured operator D_M P̂_{G_j}, D_M := E† M E G_j† (generator level, p. 24: P̂_M̃ = D_M P̂_M); reason: the generator-level proxy of p. 24; factor proxies with Eq. (152) give the same operator up to the common sign of moving the dressings past the factors
--   - reading: 'there exists a Clifford circuit that exactly reproduces its measurement probabilities' → part 1 for every valid proxy set and stabilized φ₀ (the correctness of Algorithm 1), part 2 the existence of such data under the Sec. VI C choice of generators; reason: existence of valid proxies is shown in Sec. VII B under that choice
--   - reading: valid Pauli proxies → IsValidProxySet, which includes Hermitian proxies; reason: the proxies are the stabilizer generators of the input Pauli-stabilizer state (p. 24)
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. I A, p. 2; Algorithm 1, Sec. VII C, p. 24

import Mathlib
import Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy

open Matrix

namespace CliffStabSim.Update

/-- Main result (arXiv:2609.16929v1, Sec. I A, p. 2; Algorithm 1, p. 24): for an admissible set
of generators uniquely stabilizing `ψ₀`,
1. for every valid set of Pauli proxies `P̂` and every normalized state `φ₀` stabilized by the
   proxies, every protocol (any sequence of Pauli-or-hook errors and noisy protocol measurements)
   assigns every outcome sequence the same probability as the Pauli-proxy measurements of
   Algorithm 1 on `φ₀`, and every Pauli-proxy measured operator is a Hermitian Pauli operator;
2. if the generators are chosen as primary generators and independent elements of `B_init`,
   such `P̂` and `φ₀` exist. -/
theorem clifford_circuit_reproduces {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (ψ₀ : Vec n) (hA : Admissible F Q) (hψ₀ : IsUnitVec ψ₀) (hst : ∀ j, F.gen j *ᵥ ψ₀ = ψ₀) :
    (∀ P : Fin n → Op n, IsValidProxySet F P → ∀ φ₀ : Vec n, IsUnitVec φ₀ →
        (∀ j, P j *ᵥ φ₀ = φ₀) →
        (∀ steps : List (PStep n), (∀ s ∈ steps, s.Valid F) → ∀ bs : List Bool,
            sqNorm (noisyAmp steps bs ψ₀) = sqNorm (proxyAmp F P steps 1 bs φ₀)) ∧
        (∀ E ∈ Submonoid.closure (dataErrors F), ∀ j : Fin n, ∀ M ∈ effMeasuredOf F j,
            IsPauli (proxyOp F P E M j) ∧ (proxyOp F P E M j)ᴴ = proxyOp F P E M j)) ∧
      (PrimaryChoice F → ∃ (P : Fin n → Op n) (φ₀ : Vec n),
        IsValidProxySet F P ∧ IsUnitVec φ₀ ∧ ∀ j, P j *ᵥ φ₀ = φ₀) := by sorry

end CliffStabSim.Update
