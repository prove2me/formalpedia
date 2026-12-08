-- Prove2me | Theorems.hex_71.hex_e2.Thm_QMA2QuantumSep_lemma_B_1
-- name    : QMA2QuantumSep.lemma_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:26.537415+00:00
-- url     : https://prove2.me/theorems/71e28494-93f0-5d7f-8152-4a5d2bdc5d9a
-- title:
--   Lemma B.1: $k=\lceil\log_{4/3}(1/s)\rceil$ parallel queries give a QMA(2) verifier for $\mathsf{AES}_D$ with witnesses of dimension $D^k$, completeness $1$ and soundness $s$
-- statement:
--   For every $D\ge1$, every $s$ with $0<s\le1$ and $k=\lceil\log_{4/3}(1/s)\rceil$, there is a QMA(2) verifier for $\mathsf{AES}_D$ that makes $k$ queries to the oracle $U_P$, takes as input a pair of unentangled witnesses each of dimension $D^k$, and has completeness $1$ and soundness $s$.
--
--   Differences from the source:
--   - reading: every s ≤ 1 → 0 < s ≤ 1; reason: k = ⌈log_{4/3}(1/s)⌉ is undefined for s ≤ 0; Real.logb would return a junk value there
--   - reading: 'a QMA(2) verifier' (the problem is not named in the statement) → a QMA(2) verifier deciding AES_D; reason: the proof amplifies the verifier of Proposition 5.3 for AES_D, and Corollary 6.3 applies it to AES_D
--   - encoding: k = ⌈log_{4/3}(1/s)⌉ → k : ℕ with k = ⌈Real.logb (4/3) (1/s)⌉₊; reason: log_{4/3}(1/s) ≥ 0 on 0 < s ≤ 1, so the natural ceiling is the ceiling
--   - encoding: registers ℂ^D for any D → 1 ≤ D; reason: a 0-dimensional register has no state, so no verifier exists and AES_0 has no instances (Y_0 = N_0 = ∅); the condition only excludes this undefined case
--   - encoding: QMA / QMA(2) verifier in the query model (footnote 4: efficiency ignored, only queries to U_P count) → QVerifier: witness register ⊗ workspace (oracle register ℂ²⊗ℂ^D⊗ℂ^D and ℂ^{W+1}, any W) started in a fixed basis state, unitaries V_0..V_q interleaved with q applications of U_P on the oracle register, projective accepting measurement; reason: querying another register is a swap inside the adjacent V_i; a fixed basis state is |0⟩ up to relabelling; a two-outcome POVM becomes projective after enlarging W (Naimark)
--   - encoding: witness states ρ (QMA) and product witnesses σ₁ ⊗ σ₂ (QMA(2)) → density matrices ρ (WildeQIT.IsDensityOperator) and Kronecker products ρ₁ ⊗ ρ₂ of density matrices; reason: the paper's witnesses are quantum states; mixed states are allowed, as in [Wat09]
--   - reading: Y_D defined from one fixed rank-one product projector ψ ⊗ ϕ (Definition 5.2) → the statement holds for every choice of unit vectors ψ, ϕ (yesAES ψ ϕ); reason: Y_D = {(U⊗V)(ψ⊗ϕ)(U⊗V)†} is the same set for every choice, since all rank-one product projectors are locally unitarily equivalent
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Lemma B.1, p. 24

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Lemma B.1 (arXiv:2609.02865v1, p. 24). For every `s ≤ 1` and `k = ⌈log_{4/3}(1/s)⌉`, there is a
QMA(2) verifier (for `AES_D`) that makes `k` queries to the oracle, takes as input a pair of
unentangled witnesses each of dimension `D^k`, and has completeness `1` and soundness `s`.

Read for `0 < s ≤ 1` (where `log_{4/3}(1/s)` is defined) and `1 ≤ D`. -/
theorem lemma_B_1 (D : ℕ) (hD : 1 ≤ D) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (k : ℕ)
    (hk : k = ⌈Real.logb (4 / 3) (1 / s)⌉₊) :
    ∃ A : QMA2QueryVerifier D (D ^ k) (D ^ k) k, ∀ ψ ϕ : Fin D → ℂ, IsUnitVec ψ → IsUnitVec ϕ →
      DecidesAES2 A ψ ϕ 1 s := by sorry

end QMA2QuantumSep
