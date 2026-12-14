-- Prove2me | Theorems.hex_d1.hex_de.Thm_QCloneFan_cnot_bell_copy
-- name    : QCloneFan.cnot_bell_copy
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:34.978293+00:00
-- url     : https://prove2.me/theorems/d1de6789-ec62-562f-803a-fb734b16b983
-- title:
--   Sec. VI.A — local CNOTs copy an unknown Bell state of {Ψ⁺, Φ⁺} onto one Φ⁺ resource
-- statement:
--   Alice holds `A₁, A₂`, Bob holds `B₁, B₂`; with one known resource `|Φ⁺⟩_{A₂B₂}`, the local gates `CNOT_{A₁→A₂} ⊗ CNOT_{B₁→B₂}` copy either unknown Bell state of `{|Ψ⁺⟩, |Φ⁺⟩}` (253): `|Ψ⁺⟩_{A₁B₁}|Φ⁺⟩_{A₂B₂} ↦ |Ψ⁺⟩_{A₁B₁}|Ψ⁺⟩_{A₂B₂}` and `|Φ⁺⟩|Φ⁺⟩ ↦ |Φ⁺⟩|Φ⁺⟩` (registers `((A₁, B₁), (A₂, B₂))`).
--
--   Differences from the source:
--   - encoding: CNOT_{A₁→A₂} ⊗ CNOT_{B₁→B₂} → localCnot 2 on registers ((A₁, B₁), (A₂, B₂)); reason: as in the scheme of p. 56
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VI.A (CNOT scheme), p. 56

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VI.A, CNOT scheme** (arXiv:1301.2956v4, p. 56; Ghosh et al.). Alice holds `A₁, A₂`, Bob holds
`B₁, B₂`; with one known resource `|Φ⁺⟩_{A₂B₂}`, the local gates `CNOT_{A₁→A₂} ⊗ CNOT_{B₁→B₂}` copy
either unknown Bell state of `{|Ψ⁺⟩, |Φ⁺⟩}` (253):
`|Ψ⁺⟩_{A₁B₁}|Φ⁺⟩_{A₂B₂} ↦ |Ψ⁺⟩_{A₁B₁}|Ψ⁺⟩_{A₂B₂}` and `|Φ⁺⟩|Φ⁺⟩ ↦ |Φ⁺⟩|Φ⁺⟩`
(registers `((A₁, B₁), (A₂, B₂))`). -/
theorem cnot_bell_copy :
    let Φp := bell 2 0 0
    let Ψp := bell 2 1 0
    localCnot 2 *ᵥ (fun p => Ψp p.1 * Φp p.2) = (fun p => Ψp p.1 * Ψp p.2) ∧
    localCnot 2 *ᵥ (fun p => Φp p.1 * Φp p.2) = (fun p => Φp p.1 * Φp p.2) := by sorry

end QCloneFan
