-- Prove2me | Theorems.hex_b1.hex_29.Thm_DIQKDCollective_step_3_conditional_entropy
-- name    : DIQKDCollective.step_3_conditional_entropy
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:12.800582+00:00
-- url     : https://prove2.me/theorems/b1298c2a-3f34-5807-9697-b093ce576da4
-- title:
--   Proof, Step 3, Eq. (7) — Eve's conditional entropies and $\chi_\lambda\le H(\lambda)-h(\lambda_{\Phi^+}+\lambda_{\Phi^-})$ (corrected: equality clause)
-- statement:
--   Let $\lambda$ be ordered Bell weights ($\lambda_{\Phi^+}\ge\lambda_{\Psi^-}$, $\lambda_{\Phi^+}\ge\lambda_{\Phi^-}\ge\lambda_{\Psi^+}$, a probability vector), let Eve hold the purification $|\psi_\lambda\rangle=\sum_k\sqrt{\lambda_k}|\mathrm{Bell}_k\rangle|k\rangle$, and let $B_1=\cos\varphi\,\sigma_z+\sin\varphi\,\sigma_x$. Let $\rho_{E|b}$ be Eve's normalized state given Bob's outcome $b=\pm1$. Then
--   1. $S(\rho_{E|+1})=S(\rho_{E|-1})$;
--   2. $S(\rho_{E|b})\ge h(\lambda_{\Phi^+}+\lambda_{\Phi^-})$;
--   3. equality holds in 2 if and only if $\sin\varphi=0$ (that is, $B_1=\pm\sigma_z$), or $\lambda_{\Phi^-}=\lambda_{\Psi^+}$, or $\lambda_{\Phi^+}=\lambda_{\Psi^-}$;
--   4. $\chi_\lambda(B_1:E)\le H(\lambda)-h(\lambda_{\Phi^+}+\lambda_{\Phi^-})$ (7), where $\chi_\lambda$ is the symmetrized Holevo quantity and $H$ the Shannon entropy in bits.
--
--   Differences from the source:
--   - correction: "with equality if and only if B1 = σz" → equality iff sin φ = 0 (B1 = ±σz) or λΦ− = λΨ+ or λΦ+ = λΨ−; reason: the printed clause is false. B1 = −σz (φ = π) also gives equality. For λ = (0.7, 0.1, 0.1, 0.1) (λΦ− = λΨ+) equality holds at every φ (S(ρ_E|b) = h(0.8) = 0.72193 at φ = 0, 0.3, 1, π/2). For λ = (0.4, 0.4, 0.2, 0) (λΦ+ = λΨ−) equality holds at φ = π/2, 2.5. Numerical evidence: 18000 (λ, φ) pairs, including ties, in which equality occurs exactly in these three cases (DISPROOF.md)
--   - encoding: outcomes b1 = 0, 1 → outcomes b = ±1 (Bool, true = +1); reason: p. 2 labels all outcomes ±1
--   - reading: χ_λ(B1 : E) → the symmetrized Holevo quantity chiSym of |ψ_λ⟩ for B1; reason: the proof concerns the symmetrized χ; for a Bell-diagonal state Bob's marginal is uniform, so it equals the unsymmetrized one
--   - encoding: Eve holds a purification of ρ_λ → |ψ_λ⟩ = Σ_k √λ_k |Bell_k⟩|k⟩ on (ℂ²⊗ℂ²) ⊗ ℂ⁴; reason: the Holevo quantity and the conditional entropies do not depend on the purification chosen
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 3, conditional entropies and Eq. (7) (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 3, conditional entropies and Eq. (7)** (p. 3), with the equality clause
corrected. Let `λ` be ordered Bell weights, Eve hold `|ψ_λ⟩`, and `B₁ = cos φ σz + sin φ σx`.
Eve's normalized conditional states `ρ_{E|b}` for the two outcomes `b = ±1` have
(i) equal entropies, (ii) entropy `≥ h(λ_{Φ⁺} + λ_{Φ⁻})`, (iii) with equality if and only if
`sin φ = 0` (`B₁ = ±σz`) or `λ_{Φ⁻} = λ_{Ψ⁺}` or `λ_{Φ⁺} = λ_{Ψ⁻}`; and
(iv) `χ_λ(B₁ : E) ≤ H(λ) − h(λ_{Φ⁺} + λ_{Φ⁻})` (Eq. (7)). -/
theorem step_3_conditional_entropy (lam : Fin 4 → ℝ) (hlam : IsProb4 lam) (hord : IsOrdered lam)
    (φ : ℝ) :
    let ρ := proj (purifBell lam)
    let B := ofObs (xzObs φ)
    ShadowTomography.QuantumLB.vnEntropy (eveCond ρ B true) =
        ShadowTomography.QuantumLB.vnEntropy (eveCond ρ B false) ∧
      (∀ y, WildeQIT.binaryEntropy (lam 0 + lam 2) ≤
        ShadowTomography.QuantumLB.vnEntropy (eveCond ρ B y)) ∧
      (∀ y, ShadowTomography.QuantumLB.vnEntropy (eveCond ρ B y) =
          WildeQIT.binaryEntropy (lam 0 + lam 2) ↔
        (Real.sin φ = 0 ∨ lam 2 = lam 3 ∨ lam 0 = lam 1)) ∧
      chiSym ρ B ≤ shannon lam - WildeQIT.binaryEntropy (lam 0 + lam 2) := by sorry

end DIQKDCollective
