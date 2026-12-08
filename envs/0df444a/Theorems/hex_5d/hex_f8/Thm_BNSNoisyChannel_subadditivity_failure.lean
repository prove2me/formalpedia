-- Prove2me | Theorems.hex_5d.hex_f8.Thm_BNSNoisyChannel_subadditivity_failure
-- name    : BNSNoisyChannel.subadditivity_failure
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:29.099015+00:00
-- url     : https://prove2.me/theorems/5df8d7ac-7493-56fb-ba23-1c2b9bb643f8
-- title:
--   Example 2 (failure of subadditivity of coherent information) — $I(\rho_{12},\mathcal E\otimes\mathcal E)=2>0=I(\rho_1,\mathcal E)+I(\rho_2,\mathcal E)$
-- statement:
--   Let system 1 be qubits $A,B$ and system 2 qubits $C,D$, and
--   $$\rho_{12}=\frac{I_A}2\otimes|\psi_{BD}\rangle\langle\psi_{BD}|\otimes\frac{I_C}2\qquad(7.55)$$
--   with $|\psi_{BD}\rangle$ any of the four Bell states; $\rho_1=\operatorname{tr}_2\rho_{12}$, $\rho_2=\operatorname{tr}_1\rho_{12}$. Let $\mathcal E$ be the two-qubit operation $\mathcal E(\rho_{AB})=\rho_A\otimes|0\rangle\langle0|$ (it keeps the first qubit and resets the second, (7.56)–(7.57)). Then $\mathcal E$ is trace-preserving, $\rho_{12}$ is a density operator,
--   $$I(\rho_1,\mathcal E)=I(\rho_2,\mathcal E)=0,\qquad I(\rho_{12},\mathcal E\otimes\mathcal E)=2\qquad(7.58)\text{–}(7.59),$$
--   and so $I(\rho_{12},\mathcal E\otimes\mathcal E)>I(\rho_1,\mathcal E)+I(\rho_2,\mathcal E)$ (7.54).
--
--   Differences from the source:
--   - reading: '|psi_BD> is a Bell state' → each of the four Bell states (the statement is made for all four); reason: the paper does not say which Bell state; the computation is the same for all four, so each reading is covered
--   - encoding: four qubits A, B, C, D with E acting on (A, B) and on (C, D) → operators on ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ordered (A, B), (C, D); E ⊗ E the tensor product of operations on the two pairs; reason: the paper's system 1 = AB and system 2 = CD; same instance
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Example 2 (failure of subadditivity of coherent information, Sec. VII E), p. 13

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_08.hex_9c.Def_BNSNoisyChannel_Examples

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII E, Example 2 (failure of subadditivity of coherent information), Eqs. (7.54)–(7.59),
p. 13: let system 1 be qubits `A, B` and system 2 qubits `C, D`,
`ρ₁₂ = I_A/2 ⊗ |ψ_{BD}⟩⟨ψ_{BD}| ⊗ I_C/2` with `|ψ_{BD}⟩` any of the four Bell states,
`ρ₁ = tr₂ ρ₁₂`, `ρ₂ = tr₁ ρ₁₂`, and `E(ρ_{AB}) = ρ_A ⊗ |0⟩⟨0|` (trace-preserving). Then
`I(ρ₁, E) = I(ρ₂, E) = 0` and `I(ρ₁₂, E ⊗ E) = 2`, so `I(ρ₁₂, E ⊗ E) > I(ρ₁, E) + I(ρ₂, E)`. -/
theorem subadditivity_failure :
    IsChannel ex2Channel ∧
    ∀ k : Fin 4, IsDensity (ex2State k) ∧
      coherentInfo (ptraceRight (ex2State k)) ex2Channel = 0 ∧
      coherentInfo (ptraceLeft (ex2State k)) ex2Channel = 0 ∧
      coherentInfo (ex2State k) (tensorOp ex2Channel ex2Channel) = 2 ∧
      coherentInfo (ptraceRight (ex2State k)) ex2Channel +
          coherentInfo (ptraceLeft (ex2State k)) ex2Channel <
        coherentInfo (ex2State k) (tensorOp ex2Channel ex2Channel) := by sorry

end BNSNoisyChannel
