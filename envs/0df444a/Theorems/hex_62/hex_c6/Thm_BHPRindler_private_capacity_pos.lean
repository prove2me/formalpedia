-- Prove2me | Theorems.hex_62.hex_c6.Thm_BHPRindler_private_capacity_pos
-- name    : BHPRindler.private_capacity_pos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:54.455472+00:00
-- url     : https://prove2.me/theorems/62c6f9af-af21-5005-a437-bbcd43e3c47a
-- title:
--   Main result (Sec. 1) — $Q_p(\mathrm{id},\mathcal E)>0$ for $z>0$ and $Q_p\to\frac12\log_2d$ as $z\to1$
-- statement:
--   For every $d\ge2$: the private quantum capacity (Definition 4) of the wiretap channel whose Alice–Bob channel is the identity on $\mathbb C^d$ and whose Alice–Eve channel is the qudit Unruh channel $\mathcal E_z$ is strictly positive for every $0<z<1$ (every nonzero eavesdropper acceleration), and tends to $\frac12\log_2d$ as $z\to1^-$ (Fig. 8, p. 34).
--
--   Differences from the source:
--   - reading: positive for all nonzero eavesdropper accelerations; approaches ½ log d in the limit of infinite acceleration → 0 < Q_p for 0 < z < 1, and Q_p → ½ log₂ d as z → 1⁻; reason: z = 0 is zero acceleration; Fig. 8 is plotted in dits, its caption’s ½ log d is in bits
--   - encoding: real-valued capacity and limit → EReal-valued capacity, limit in EReal along 𝓝[<] 1; reason: Lean convention for the supremum
--   - reading: log → Real.logb 2; reason: capacities are in qubits/bits per channel use (Figs. 6–8, standing assumption)
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Main result (Sec. 1, PDF 4): Qp(id, E) > 0 for every nonzero acceleration, p. 4

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Main result, Sec. 1** (arXiv:1007.0997v3, p. 4; Fig. 8 caption, p. 34). For every `d ≥ 2`,
the private quantum capacity `Q_p(id, E)` of the wiretap channel with noiseless Alice–Bob channel
and the qudit Unruh channel to Eve is strictly positive for every nonzero eavesdropper
acceleration (`0 < z < 1`) and approaches `½ log₂ d` in the limit of infinite acceleration. -/
theorem private_capacity_pos (d : ℕ) (hd : 2 ≤ d) :
    (∀ z : ℝ, 0 < z → z < 1 → 0 < privateQuantumCapacity (idFam (Fin d)) (unruhFam d z)) ∧
    Tendsto (fun z : ℝ => privateQuantumCapacity (idFam (Fin d)) (unruhFam d z)) (𝓝[<] 1)
      (𝓝 (((1 / 2 : ℝ) * Real.logb 2 d : ℝ) : EReal)) := by sorry

end BHPRindler
