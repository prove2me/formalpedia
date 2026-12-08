-- Prove2me | Theorems.hex_84.hex_0f.Thm_DIQKDCollective_step_2
-- name    : DIQKDCollective.step_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:14.384365+00:00
-- url     : https://prove2.me/theorems/840f9d1f-e0b4-52d5-88ea-6282252ec0fc
-- title:
--   Proof, Step 2 — each component can be taken Bell-diagonal with $(x,z)$-plane measurements; outcome flips are the operation $\rho\mapsto(\sigma_y\otimes\sigma_y)\rho(\sigma_y\otimes\sigma_y)$
-- statement:
--   **(a) Domination.** Let $|\psi\rangle\in(\mathbb C^2\otimes\mathbb C^2)_{AB}\otimes\mathbb C^4_E$ be a unit vector, so that Eve holds a purification of the two-qubit state $\rho=\operatorname{Tr}_E|\psi\rangle\langle\psi|$, and let $A_1,A_2,B_1,B_2$ be qubit $\pm1$-observables. Then there are ordered Bell weights $\lambda$ ($\lambda_{\Phi^+}\ge\lambda_{\Psi^-}$, $\lambda_{\Phi^+}\ge\lambda_{\Phi^-}\ge\lambda_{\Psi^+}$) and observables $A_1',A_2',B_1',B_2'$, each of the form $\cos\theta\,\sigma_z+\sin\theta\,\sigma_x$ or $\pm I$, such that
--   $$S(\rho_\lambda;A',B')=S(\rho;A,B)\quad\text{and}\quad\chi_{\mathrm{sym}}(|\psi\rangle,B_1)\le\chi_{\mathrm{sym}}(|\psi_\lambda\rangle,B_1').$$
--   Here $\rho_\lambda$ is the Bell-diagonal state and Eve holds its purification $|\psi_\lambda\rangle$.
--
--   **(b) Outcome flips as an operation.** For every operator $\rho_{ABE}$ on $(\mathbb C^2\otimes\mathbb C^2)\otimes\mathbb C^e$ and all $(x,z)$-plane observables $\cos\theta\,\sigma_z+\sin\theta\,\sigma_x$ (Alice) and $\cos\varphi\,\sigma_z+\sin\varphi\,\sigma_x$ (Bob), let $\tilde\rho=(\sigma_y\otimes\sigma_y\otimes I_E)\rho(\sigma_y\otimes\sigma_y\otimes I_E)$. Then
--   $$P_{\tilde\rho}(a=x,b=y)=P_\rho(a=-x,b=-y),\qquad\sigma_y(\tilde\rho)=\sigma_{-y}(\rho)$$
--   for Eve's conditional states given Bob's outcome. So flipping both outcome bits is the same as the quantum operation $\rho\mapsto\tilde\rho$, and Eve's information does not change.
--
--   Differences from the source:
--   - reading: "Each state ρ^c_AB can be taken to be a Bell-diagonal state and the measurements … in the (x, z) plane" → existence of ordered Bell weights λ and (x, z)-plane-or-±I observables with the same CHSH value and a symmetrized Holevo quantity on B1 at least as large; reason: "can be taken" means that Eve loses nothing; the CHSH value is the observed parameter
--   - reading: measurements in the (x, z) plane → cos θ σz + sin θ σx, or ±I; reason: a qubit ±1-observable can be ±I (from a 1×1 Jordan block of Step 1), and the paper does not exclude it
--   - reading: "view the classical flipping of the outcomes as the quantum operation ρ → (σy ⊗ σy)ρ(σy ⊗ σy) … without changing Eve's information" → part (b): the identities for the joint distributions and for Eve's conditional states; reason: this is the content of the sentence for (x, z)-plane measurements
--   - generalization: the state ρ that Eve distributes → part (b) holds for every operator ρ_ABE; reason: the identities are linear; density operators are a special case
--   - encoding: Eve holds a purification of ρ → a unit vector ψ on (ℂ²⊗ℂ²) ⊗ ℂ⁴; for ρ_λ the purification |ψ_λ⟩ = Σ√λ_k|Bell_k⟩|k⟩; reason: the Holevo quantity does not depend on the purification chosen
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 2 (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 2** (p. 3). Each two-qubit component can be taken Bell-diagonal with
measurements in the `(x, z)` plane, in two parts.

(a) Domination: for every two-qubit state with Eve holding a purification `ψ` (on
`(ℂ²⊗ℂ²) ⊗ ℂ⁴`) and every qubit `±1`-observables `A₁, A₂, B₁, B₂`, there are ordered Bell
weights `λ` and observables `A₁', A₂', B₁', B₂'`, each `cos θ σz + sin θ σx` or `±I`, such that
the Bell-diagonal state `ρ_λ` (Eve holding `|ψ_λ⟩`) has the same CHSH value and Eve's
symmetrized Holevo quantity on `B₁` is no smaller.

(b) Flipping both outcomes of `(x, z)`-plane measurements is the operation
`ρ ↦ (σy⊗σy) ρ (σy⊗σy)`: on any operator `ρ_ABE` it negates both outcomes in every joint
distribution and exchanges Eve's conditional states for the two outcomes of `B₁`. -/
theorem step_2 :
    (∀ (ψ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ) (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnitVec ψ → IsQubitObs A₁ → IsQubitObs A₂ → IsQubitObs B₁ → IsQubitObs B₂ →
      ∃ (lam : Fin 4 → ℝ) (A₁' A₂' B₁' B₂' : Matrix (Fin 2) (Fin 2) ℂ),
        IsProb4 lam ∧ IsOrdered lam ∧
        IsXZOrTrivial A₁' ∧ IsXZOrTrivial A₂' ∧ IsXZOrTrivial B₁' ∧ IsXZOrTrivial B₂' ∧
        chsh (bellDiag lam) (ofObs A₁') (ofObs A₂') (ofObs B₁') (ofObs B₂') =
          chsh (traceOutE (proj ψ)) (ofObs A₁) (ofObs A₂) (ofObs B₁) (ofObs B₂) ∧
        chiSym (proj ψ) (ofObs B₁) ≤ chiSym (proj (purifBell lam)) (ofObs B₁')) ∧
    (∀ (e : Type) [Fintype e] [DecidableEq e]
      (ρ : Matrix ((Fin 2 × Fin 2) × e) ((Fin 2 × Fin 2) × e) ℂ) (θ φ : ℝ) (x y : Bool),
      let Y : Matrix ((Fin 2 × Fin 2) × e) ((Fin 2 × Fin 2) × e) ℂ :=
        (σy ⊗ₖ σy) ⊗ₖ (1 : Matrix e e ℂ)
      jointProb (traceOutE (Y * ρ * Y)) (ofObs (xzObs θ)) (ofObs (xzObs φ)) x y =
          jointProb (traceOutE ρ) (ofObs (xzObs θ)) (ofObs (xzObs φ)) (!x) (!y) ∧
        eveBranch (Y * ρ * Y) (ofObs (xzObs φ)) y = eveBranch ρ (ofObs (xzObs φ)) (!y)) := by sorry

end DIQKDCollective
