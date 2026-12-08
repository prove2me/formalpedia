-- Prove2me | Theorems.hex_54.hex_49.Thm_BHPRindler_quantum_capacity_pos
-- name    : BHPRindler.quantum_capacity_pos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:35.368479+00:00
-- url     : https://prove2.me/theorems/54495457-e4f8-5446-8d8f-c6f38afec514
-- title:
--   Main result (Sec. 1) — $Q(\mathcal E)>0$ for every acceleration, and $Q(\mathcal E)\to0$ only as $z\to1$
-- statement:
--   For every $d\ge2$: the quantum capacity (Definition 1) of the qudit Unruh channel $\mathcal E_z$ is strictly positive for every $0\le z<1$ (every finite acceleration, including zero), and $Q(\mathcal E_z)\to0$ as $z\to1^-$ (infinite acceleration).
--
--   Differences from the source:
--   - reading: for all accelerations, reaching zero only in the limit of infinite acceleration → 0 < Q(E_z) for all 0 ≤ z < 1, and Q(E_z) → 0 as z → 1⁻; reason: z = tanh² r = e^{−Ω} increases with the acceleration; finite accelerations are z < 1
--   - encoding: real-valued capacity and limit → EReal-valued capacity, limit in EReal along 𝓝[<] 1; reason: Lean convention for the supremum
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Main result (Sec. 1, PDF 3): Q(E) > 0 for every acceleration, p. 3

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Main result, Sec. 1** (arXiv:1007.0997v3, p. 3). For every `d ≥ 2`, the quantum capacity of
the qudit Unruh channel is strictly positive for every acceleration (`0 ≤ z < 1`) and tends to
`0` only in the limit of infinite acceleration (`z → 1⁻`). -/
theorem quantum_capacity_pos (d : ℕ) (hd : 2 ≤ d) :
    (∀ z : ℝ, 0 ≤ z → z < 1 → 0 < quantumCapacity (unruhFam d z)) ∧
    Tendsto (fun z : ℝ => quantumCapacity (unruhFam d z)) (𝓝[<] 1) (𝓝 0) := by sorry

end BHPRindler
