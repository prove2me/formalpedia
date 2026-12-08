-- Prove2me | Theorems.hex_bf.hex_86.Thm_DIQKDCollective_step_4_mixture
-- name    : DIQKDCollective.step_4_mixture
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:53.680416+00:00
-- url     : https://prove2.me/theorems/bf86ab34-cf3b-51e0-aa64-011e2f36052d
-- title:
--   Proof, Step 4 — for a mixture of Bell-diagonal states with $(x,z)$-plane measurements, $\chi(B_1:E)=\sum_\lambda p_\lambda\chi_\lambda(B_1:E)$
-- statement:
--   Let Eve send the Bell-diagonal state $\rho_{\lambda^c}$ with probability $p_c$ ($c=1,\dots,k$, $\sum_cp_c=1$). The label $c$ is known to her and selects the devices' measurements, and she holds the purification $|\psi_{\lambda^c}\rangle$. Let $B_1$ measure $\cos\varphi_c\,\sigma_z+\sin\varphi_c\,\sigma_x$ on component $c$. Then Eve's symmetrized Holevo quantity is the average:
--   $$\chi(B_1:E)=\sum_cp_c\,\chi_{\lambda^c}(B_1:E).$$
--
--   Differences from the source:
--   - reading: a mixture Σ_λ p_λ ρ_λ sent by Eve, who chooses the measurements → the qubit-mixture attack mixState with ψ_c = |ψ_{λ^c}⟩, where the label c is held by Alice's and Bob's devices and by Eve; reason: as in Step 1, the label is a classical ancilla known to Eve that selects the measurements
--   - encoding: Σ_λ p_λ over the components → a finite family indexed by Fin k; reason: the paper's sum is a finite mixture
--   - reading: χ(B1 : E), χ_λ(B1 : E) → the symmetrized Holevo quantity chiSym on both sides; reason: the proof concerns the symmetrized χ
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 4, mixture identity (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 4, mixture identity** (p. 3). If Eve sends the Bell-diagonal state `ρ_{λ^c}`
with probability `p_c` (the label `c` known to her and to the devices, Eve holding `|ψ_{λ^c}⟩`)
and `B₁` measures `cos φ_c σz + sin φ_c σx` on component `c`, then
`χ(B₁ : E) = Σ_c p_c χ_{λ^c}(B₁ : E)`. -/
theorem step_4_mixture (k : ℕ) (p : Fin k → ℝ) (lam : Fin k → Fin 4 → ℝ) (φ : Fin k → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hsum : ∑ c, p c = 1) (hlam : ∀ c, IsProb4 (lam c)) :
    chiSym (mixState p (fun c => purifBell (lam c))) (mixPOVM (fun c => xzObs (φ c))) =
      ∑ c, p c * chiSym (proj (purifBell (lam c))) (ofObs (xzObs (φ c))) := by sorry

end DIQKDCollective
