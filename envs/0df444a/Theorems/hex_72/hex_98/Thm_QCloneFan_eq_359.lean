-- Prove2me | Theorems.hex_72.hex_98.Thm_QCloneFan_eq_359
-- name    : QCloneFan.eq_359
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:29.142018+00:00
-- url     : https://prove2.me/theorems/72988a32-4faf-5f59-83e7-fd4debd88e7f
-- title:
--   Eqs. (353)-(359) — the circuit (355) with angles (358) prepares (1/√2)|00⟩ + (1/2)(|01⟩ + |10⟩)
-- statement:
--   With the rotation (353) read as `R̂(ϑ)|0⟩ = cos ϑ|0⟩ + sin ϑ|1⟩`, `R̂(ϑ)|1⟩ = −sin ϑ|0⟩ + cos ϑ|1⟩` (Bužek et al.'s convention, under which (357) prepares the universal-cloner state) and `CNOT_{jk}` with control `j`, target `k`, the preparation circuit (355) `R̂₂(ϑ₃) CNOT₃₂ R̂₃(ϑ₂) CNOT₂₃ R̂₂(ϑ₁)|0⟩₂|0⟩₃` with the angles (358) `ϑ₁ = ϑ₃ = arcsin (1/2 − 1/(2√3))^{1/2}`, `ϑ₂ = −arcsin (1/2 − √3/4)^{1/2}` outputs (359) `(1/√2)|00⟩ + (1/2)(|01⟩ + |10⟩)` (qubits `(a₂, a₃)`).
--
--   Differences from the source:
--   - reading: R̂(ϑ) = [[cos ϑ, sin ϑ], [−sin ϑ, cos ϑ]] (353) → R̂(ϑ)|0⟩ = cos ϑ|0⟩ + sin ϑ|1⟩, R̂(ϑ)|1⟩ = −sin ϑ|0⟩ + cos ϑ|1⟩ (the printed matrix read row by row, Bužek et al.); reason: read column-wise the circuit outputs (0.816, −0.289, −0.289, 0.408), not (359), and (357) does not prepare the universal-cloner state; read row-wise both hold (numerical check)
--   - encoding: CNOT_{jk} (control j, target k), qubits a₂, a₃ → gcnot 2 (control a₂) and its mirror (control a₃) on Fin 2 × Fin 2 = (a₂, a₃); reason: as in (355)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. X.A, Eqs. (355)-(359), p. 79

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. X.A, Eqs. (353)-(359)** (arXiv:1301.2956v4, p. 79; Fan et al.). With the rotation (353)
read as `R̂(ϑ)|0⟩ = cos ϑ|0⟩ + sin ϑ|1⟩`, `R̂(ϑ)|1⟩ = −sin ϑ|0⟩ + cos ϑ|1⟩` (Bužek et al.'s
convention, under which (357) prepares the universal-cloner state) and `CNOT_{jk}` with control `j`,
target `k`, the preparation circuit (355) `R̂₂(ϑ₃) CNOT₃₂ R̂₃(ϑ₂) CNOT₂₃ R̂₂(ϑ₁)|0⟩₂|0⟩₃` with the
angles (358) `ϑ₁ = ϑ₃ = arcsin (1/2 − 1/(2√3))^{1/2}`, `ϑ₂ = −arcsin (1/2 − √3/4)^{1/2}` outputs
(359) `(1/√2)|00⟩ + (1/2)(|01⟩ + |10⟩)` (qubits `(a₂, a₃)`). -/
theorem eq_359 :
    let rot : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ =>
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]
    let ϑ₁ : ℝ := Real.arcsin (Real.sqrt (1 / 2 - 1 / (2 * Real.sqrt 3)))
    let ϑ₂ : ℝ := -Real.arcsin (Real.sqrt (1 / 2 - Real.sqrt 3 / 4))
    let ϑ₃ : ℝ := ϑ₁
    let cnot₃₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q => if p.2 = q.2 ∧ p.1 = q.1 + q.2 then 1 else 0
    let Id1 : Matrix (Fin 2) (Fin 2) ℂ := 1
    ((rot ϑ₃ ⊗ₖ Id1) * cnot₃₂ * (Id1 ⊗ₖ rot ϑ₂) * gcnot 2 * (rot ϑ₁ ⊗ₖ Id1)) *ᵥ ket (0, 0) =
      fun p => if p = (0, 0) then (1 / Real.sqrt 2 : ℂ) else if p = (1, 1) then 0 else 1 / 2 := by sorry

end QCloneFan
