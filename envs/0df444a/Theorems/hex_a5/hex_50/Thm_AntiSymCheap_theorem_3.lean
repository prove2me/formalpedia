-- Prove2me | Theorems.hex_a5.hex_50.Thm_AntiSymCheap_theorem_3
-- name    : AntiSymCheap.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:06.527893+00:00
-- url     : https://prove2.me/theorems/a550c9b9-936b-5b58-a6bd-b50185292df2
-- title:
--   Theorem 3: the growth measurement (Algorithm 1) succeeds with probability $\langle\psi|\Pi^{k+1}_{\rm anti}|\psi\rangle$ and both branches are anti-symmetric
-- statement:
--   Let $W$ be a unitary on $\mathbb C^{k+1}$ with $W|0\rangle=(k+1)^{-1/2}\sum_i|i\rangle$, and let $|\psi\rangle\in(\mathbb C^d)^{\otimes(k+1)}$ be a unit vector with $\Pi^k_{\rm anti}|\psi\rangle=|\psi\rangle$. Run Algorithm 1 on $\psi$, with register qudits $1,\dots,k$ and tested qudit $k+1$. Then:
--   1. The success branch is $K_s|\psi\rangle=\Pi^{k+1}_{\rm anti}|\psi\rangle$. Hence success has probability $\|K_s\psi\|^2=\langle\psi|\Pi^{k+1}_{\rm anti}|\psi\rangle$, and the returned state is fixed by $\Pi^{k+1}_{\rm anti}$.
--   2. On failure the ancilla and active registers are in $W|0\rangle\otimes(I-\Pi^{k+1}_{\rm anti})|\psi\rangle$: the ancilla-$|c\rangle$ component is $W_{c0}(I-\Pi^{k+1}_{\rm anti})|\psi\rangle$.
--   3. The returned state $(I-\Pi^{k+1}_{\rm anti})|\psi\rangle$ is fixed by $\Pi^k_{\rm anti}$.
--
--   Differences from the source:
--   - encoding: qudits numbered 1, …, n → qudits numbered 0, …, n−1 (Fin n); reason: Lean convention; every instance is the same
--   - generalization: "it outputs a state with the claimed anti-symmetry properties in both the success and failure cases" → the exact branch vectors K_sψ = Π^{k+1}ψ and F_cψ = W_{c0}(1 − Π^{k+1})ψ, together with the anti-symmetry of both returned states; reason: the branch vectors are Eqs. (17)-(19) and (25) of the proof and imply the printed claims, which are also stated
--   - encoding: "outputs success with probability ⟨ψ|Π^{k+1}_anti|ψ⟩" → ‖K_sψ‖² = ⟨ψ|Π^{k+1}_anti ψ⟩ for the success Kraus operator K_s = (⟨0|W† ⊗ I)U_A(W|0⟩ ⊗ I); reason: Born rule for the projective measurement of step 4
--   - reading: k (range not stated) → every k ≥ 0; reason: at k = 0 the algorithm always succeeds and every claim holds
-- source:
--   arXiv:2610.06737v1, Theorem 3, p. 9

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms

/-!
# Theorem 3

arXiv:2610.06737v1, Theorem 3, p. 9 (Algorithm 1, pp. 8-9).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Theorem 3 (p. 9): Algorithm 1 on `|ψ⟩ ∈ (ℂ^d)^{⊗(k+1)}` with `Π^k_anti|ψ⟩ = |ψ⟩`, for every
admissible `W`. The register qudits are `0, …, k-1` and the tested qudit is `k` (the paper's
`1, …, k` and `k+1`). With `K_s` the success Kraus operator and `F_c` the failure branch for the
ancilla basis state `|c⟩`:
* the success branch is `K_s|ψ⟩ = Π^{k+1}_anti|ψ⟩` (Eqs. (13)-(19)), so success has probability
  `‖K_s ψ‖² = ⟨ψ|Π^{k+1}_anti|ψ⟩` and the returned state is anti-symmetric on all `k+1` qudits;
* the failure branch is `W|0⟩ ⊗ (I − Π^{k+1}_anti)|ψ⟩` (Eq. (25)), and the returned state
  `(I − Π^{k+1}_anti)|ψ⟩` is anti-symmetric on the first `k` qudits (Eqs. (26)-(28)). -/
theorem theorem_3 (d k : ℕ) (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hW : IsUniformPrep k W) (ψ : Vec d (k + 1)) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hanti : antiProj d (k + 1) k *ᵥ ψ = ψ) :
    let P := antiProj d (k + 1) (k + 1)
    let s := growthSucc d W Fin.castSucc (Fin.last k) *ᵥ ψ
    (s = P *ᵥ ψ ∧ star s ⬝ᵥ s = star ψ ⬝ᵥ (P *ᵥ ψ) ∧ P *ᵥ s = s) ∧
      (∀ c, growthFail d W Fin.castSucc (Fin.last k) c *ᵥ ψ = W c 0 • ((1 - P) *ᵥ ψ)) ∧
      antiProj d (k + 1) k *ᵥ ((1 - P) *ᵥ ψ) = (1 - P) *ᵥ ψ := by sorry

end AntiSymCheap
