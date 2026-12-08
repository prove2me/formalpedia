-- Prove2me | Theorems.hex_4d.hex_0a.Thm_QCloneFan_eq_262
-- name    : QCloneFan.eq_262
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:16:26.718994+00:00
-- url     : https://prove2.me/theorems/4d0ab8e8-4392-56bd-850f-da625ab2685d
-- title:
--   Eqs. (258)-(262) — generalized CNOT copies σ_x^j; the states (σ_z^j ⊗ I)|Φ⁺⟩ are locally copied (corrected: (262) for σ_x^j)
-- statement:
--   For prime `d`, the generalized CNOT `|a⟩|b⟩ ↦ |a⟩|b+a⟩` (258) and `|Φ⁺⟩ = d^{-1/2}Σ_k|kk⟩`, qudits `((1, 2), (3, 4))` (Alice `1, 3`, Bob `2, 4`): (i) (260) `CNOT†₁₃ ⊗ CNOT†₂₄` and `CNOT₁₃ ⊗ CNOT₂₄` fix `|Φ⁺⟩₁₂|Φ⁺⟩₃₄`; (ii) (262) holds for the shifts: `CNOT(σ_x^j ⊗ I)CNOT† = σ_x^j ⊗ σ_x^j`; (iii) (261) hence `CNOT₁₃ ⊗ CNOT₂₄` copies `(σ_x^j ⊗ I)|Φ⁺⟩₁₂` onto the resource `|Φ⁺⟩₃₄`; (iv) the set `|Ψ_j⟩ = (σ_z^j ⊗ I)|Φ⁺⟩` (254)-(255) is locally copied: some local unitaries `V_A` (on `1, 3`) and `V_B` (on `2, 4`) map `|Ψ_j⟩₁₂|Φ⁺⟩₃₄` to `|Ψ_j⟩₁₂|Ψ_j⟩₃₄` for every `j`; (v) as printed for the diagonal `U_j = σ_z^j` of (255), (262) fails: `CNOT(σ_z^j ⊗ I)CNOT† = σ_z^j ⊗ I ≠ σ_z^j ⊗ σ_z^j` for `j ≠ 0`, and `CNOT₁₃ ⊗ CNOT₂₄` does not copy `|Ψ_j⟩` for `j ≠ 0`.
--
--   Differences from the source:
--   - correction: (262) CNOT(U_j ⊗ I)CNOT† = U_j ⊗ U_j for U_j = σ_z^j of (255) → CNOT(σ_x^j ⊗ I)CNOT† = σ_x^j ⊗ σ_x^j; for σ_z^j it is σ_z^j ⊗ I (clause v); reason: counterexample: any j ≠ 0, CNOT(σ_z^j ⊗ I)CNOT† = σ_z^j ⊗ I ≠ σ_z^j ⊗ σ_z^j and CNOT₁₃ ⊗ CNOT₂₄ fixes |Ψ_j⟩|Φ⁺⟩; the text has just turned σ_z^j into σ_x^j ("U_j → σ_x^j", p. 57)
--   - reading: "the set {|Ψ_j⟩} can be locally copied" → some local unitaries V_A (qudits 1, 3), V_B (2, 4) map |Ψ_j⟩|Φ⁺⟩ to |Ψ_j⟩|Ψ_j⟩ for every j; reason: the Hadamard step followed by the CNOT copy (iii)
--   - encoding: qudits 1, 2, 3, 4 → layout ((1, 2), (3, 4)); localCnot d, localApply; reason: Alice holds 1, 3 and Bob 2, 4
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VI.B, Eqs. (258)-(262), p. 57

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VI.B, Eqs. (258)-(262)** (arXiv:1301.2956v4, pp. 57-58), corrected. For prime `d`, the
generalized CNOT `|a⟩|b⟩ ↦ |a⟩|b+a⟩` (258) and `|Φ⁺⟩ = d^{-1/2}Σ_k|kk⟩`, qudits `((1, 2), (3, 4))`
(Alice `1, 3`, Bob `2, 4`):
(i) (260) `CNOT†₁₃ ⊗ CNOT†₂₄` and `CNOT₁₃ ⊗ CNOT₂₄` fix `|Φ⁺⟩₁₂|Φ⁺⟩₃₄`;
(ii) (262) holds for the shifts: `CNOT(σ_x^j ⊗ I)CNOT† = σ_x^j ⊗ σ_x^j`;
(iii) (261) hence `CNOT₁₃ ⊗ CNOT₂₄` copies `(σ_x^j ⊗ I)|Φ⁺⟩₁₂` onto the resource `|Φ⁺⟩₃₄`;
(iv) the set `|Ψ_j⟩ = (σ_z^j ⊗ I)|Φ⁺⟩` (254)-(255) is locally copied: some local unitaries
`V_A` (on `1, 3`) and `V_B` (on `2, 4`) map `|Ψ_j⟩₁₂|Φ⁺⟩₃₄` to `|Ψ_j⟩₁₂|Ψ_j⟩₃₄` for every `j`;
(v) as printed for the diagonal `U_j = σ_z^j` of (255), (262) fails:
`CNOT(σ_z^j ⊗ I)CNOT† = σ_z^j ⊗ I ≠ σ_z^j ⊗ σ_z^j` for `j ≠ 0`, and `CNOT₁₃ ⊗ CNOT₂₄` does not copy
`|Ψ_j⟩` for `j ≠ 0`. -/
theorem eq_262 (d : ℕ) (hd : d.Prime) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    let Φp := bell d 0 0
    let X : Fin d → Matrix (Fin d) (Fin d) ℂ := fun j => gpauli d j 0
    let Z : Fin d → Matrix (Fin d) (Fin d) ℂ := fun j => gpauli d 0 j
    let Id1 : Matrix (Fin d) (Fin d) ℂ := 1
    let ΦΦ : (Fin d × Fin d) × (Fin d × Fin d) → ℂ := fun p => Φp p.1 * Φp p.2
    let Ψ : Fin d → Fin d × Fin d → ℂ := fun j => (Z j ⊗ₖ Id1) *ᵥ Φp
    let Ξ : Fin d → Fin d × Fin d → ℂ := fun j => (X j ⊗ₖ Id1) *ᵥ Φp
    ((localCnot d)ᴴ *ᵥ ΦΦ = ΦΦ ∧ localCnot d *ᵥ ΦΦ = ΦΦ) ∧
    (∀ j, gcnot d * (X j ⊗ₖ Id1) * (gcnot d)ᴴ = X j ⊗ₖ X j) ∧
    (∀ j, localCnot d *ᵥ (fun p => Ξ j p.1 * Φp p.2) = fun p => Ξ j p.1 * Ξ j p.2) ∧
    (∃ VA VB : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      VA ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧ VB ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧
      ∀ j, localApply d VA VB (fun p => Ψ j p.1 * Φp p.2) = fun p => Ψ j p.1 * Ψ j p.2) ∧
    (∀ j, gcnot d * (Z j ⊗ₖ Id1) * (gcnot d)ᴴ = Z j ⊗ₖ Id1) ∧
    (∀ j, j ≠ 0 → gcnot d * (Z j ⊗ₖ Id1) * (gcnot d)ᴴ ≠ Z j ⊗ₖ Z j) ∧
    (∀ j, j ≠ 0 → localCnot d *ᵥ (fun p => Ψ j p.1 * Φp p.2) ≠ fun p => Ψ j p.1 * Ψ j p.2) := by sorry

end QCloneFan
