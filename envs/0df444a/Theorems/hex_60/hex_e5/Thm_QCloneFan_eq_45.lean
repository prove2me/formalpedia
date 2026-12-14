-- Prove2me | Theorems.hex_60.hex_e5.Thm_QCloneFan_eq_45
-- name    : QCloneFan.eq_45
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:00.016653+00:00
-- url     : https://prove2.me/theorems/60e58fda-ce33-5332-bf7a-5c5fbaa8ddab
-- title:
--   Eq. (45) — CNOT copies σ_x forwards and σ_z backwards
-- statement:
--   With the CNOT gate (35) (control the first qubit), `CNOT(σ_x ⊗ I)CNOT = σ_x ⊗ σ_x`, `CNOT(σ_z ⊗ I)CNOT = σ_z ⊗ I`, `CNOT(I ⊗ σ_x)CNOT = I ⊗ σ_x`, `CNOT(I ⊗ σ_z)CNOT = σ_z ⊗ σ_z`.
--
--   Differences from the source:
--   - encoding: CNOT of (35) (control the first qubit) → gcnot 2: |a⟩|b⟩ ↦ |a⟩|b+a⟩; reason: the matrix (35) in the basis |00⟩, |01⟩, |10⟩, |11⟩
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. II.F, Eq. (45), p. 16

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. II.F, Eq. (45)** (arXiv:1301.2956v4, p. 16). With the CNOT gate (35) (control the first
qubit), `CNOT(σ_x ⊗ I)CNOT = σ_x ⊗ σ_x`, `CNOT(σ_z ⊗ I)CNOT = σ_z ⊗ I`,
`CNOT(I ⊗ σ_x)CNOT = I ⊗ σ_x`, `CNOT(I ⊗ σ_z)CNOT = σ_z ⊗ σ_z`. -/
theorem eq_45 :
    gcnot 2 * (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gcnot 2 = pauliX ⊗ₖ pauliX ∧
    gcnot 2 * (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gcnot 2 =
      pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    gcnot 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) * gcnot 2 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX ∧
    gcnot 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * gcnot 2 = pauliZ ⊗ₖ pauliZ := by sorry

end QCloneFan
