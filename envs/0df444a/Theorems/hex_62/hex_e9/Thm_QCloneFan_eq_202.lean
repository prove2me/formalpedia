-- Prove2me | Theorems.hex_62.hex_e9.Thm_QCloneFan_eq_202
-- name    : QCloneFan.eq_202
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:00.172182+00:00
-- url     : https://prove2.me/theorems/62e9a806-cff1-5848-962f-914d7d9a1187
-- title:
--   Eqs. (198)-(202) — qudit phase-covariant cloner (199): outputs (200)-(201) and fidelity (202)
-- statement:
--   For `d ≥ 2`, real `α, β` with `α² + β² = 1`, phases `φ_j` and `|ψ⟩ = d^{-1/2} Σ_j e^{iφ_j}|j⟩` (198), the cloner (199) `U|j⟩|Q⟩ = α|jj⟩|R_j⟩ + (β/√(2(d−1))) Σ_{l≠j} (|jl⟩ + |lj⟩)|R_l⟩` (orthonormal `|R_j⟩`) outputs, after tracing the ancilla, (200) `α²/d Σ_j |jj⟩⟨jj| + αβ/(d√(2(d−1))) Σ_{j≠l} e^{i(φ_j−φ_l)}[|jj⟩(⟨jl|+⟨lj|) + (|jl⟩+|lj⟩)⟨ll|] + β²/(2d(d−1)) Σ_{j,j′} Σ_{l≠j,j′} e^{i(φ_j−φ_{j′})}(|jl⟩+|lj⟩)(⟨lj′|+⟨j′l|)`; both single-qudit outputs are (201) `(1/d)Σ_j|j⟩⟨j| + (αβ/d √(2/(d−1)) + β²(d−2)/(2d(d−1))) Σ_{j≠k} e^{i(φ_j−φ_k)}|j⟩⟨k|`; and the fidelity is (202) `1/d + αβ√(2(d−1))/d + β²(d−2)/(2d)`.
--
--   Differences from the source:
--   - reading: (200) printed "(⟨jl| + ⟨|lj|)" → ⟨jl| + ⟨lj|; reason: text-layer artefact; confirmed numerically
--   - encoding: orthonormal |R_j⟩ → the standard basis of ℂ^d; reason: any orthonormal family gives the same reduced states
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.G, Eqs. (199)-(202), p. 46

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.G, Eqs. (198)-(202)** (arXiv:1301.2956v4, p. 46; Fan et al.). For `d ≥ 2`, real `α, β`
with `α² + β² = 1`, phases `φ_j` and `|ψ⟩ = d^{-1/2} Σ_j e^{iφ_j}|j⟩` (198), the cloner (199)
`U|j⟩|Q⟩ = α|jj⟩|R_j⟩ + (β/√(2(d−1))) Σ_{l≠j} (|jl⟩ + |lj⟩)|R_l⟩` (orthonormal `|R_j⟩`) outputs, after
tracing the ancilla, (200)
`α²/d Σ_j |jj⟩⟨jj| + αβ/(d√(2(d−1))) Σ_{j≠l} e^{i(φ_j−φ_l)}[|jj⟩(⟨jl|+⟨lj|) + (|jl⟩+|lj⟩)⟨ll|]
 + β²/(2d(d−1)) Σ_{j,j′} Σ_{l≠j,j′} e^{i(φ_j−φ_{j′})}(|jl⟩+|lj⟩)(⟨lj′|+⟨j′l|)`;
both single-qudit outputs are (201)
`(1/d)Σ_j|j⟩⟨j| + (αβ/d √(2/(d−1)) + β²(d−2)/(2d(d−1))) Σ_{j≠k} e^{i(φ_j−φ_k)}|j⟩⟨k|`; and the
fidelity is (202) `1/d + αβ√(2(d−1))/d + β²(d−2)/(2d)`. -/
theorem eq_202 (d : ℕ) (hd : 2 ≤ d) (α β : ℝ) (hαβ : α ^ 2 + β ^ 2 = 1) (φ : Fin d → ℝ) :
    let e : Fin d → ℂ := fun j => Complex.exp (φ j * Complex.I)
    let ψ : Fin d → ℂ := fun j => e j / Real.sqrt d
    let img : Fin d → (Fin d × Fin d) × Fin d → ℂ := fun j p =>
      (if p.1 = (j, j) ∧ p.2 = j then (α : ℂ) else 0) +
      (if p.1.1 = j ∧ p.1.2 ≠ j ∧ p.2 = p.1.2 then (β / Real.sqrt (2 * (d - 1)) : ℂ) else 0) +
      (if p.1.2 = j ∧ p.1.1 ≠ j ∧ p.2 = p.1.1 then (β / Real.sqrt (2 * (d - 1)) : ℂ) else 0)
    let v : (Fin d × Fin d) × Fin d → ℂ := fun p => ∑ j, ψ j * img j p
    let ρ := QAlgorithms.traceRight (ketbra v v)
    let k2 : Fin d → Fin d → Fin d × Fin d → ℂ := fun j l => ket (j, l)
    let sy : Fin d → Fin d → Fin d × Fin d → ℂ := fun j l q => ket (j, l) q + ket (l, j) q
    let R200 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      ((α ^ 2 / d : ℝ) : ℂ) • ∑ j, ketbra (k2 j j) (k2 j j) +
      ((α * β / (d * Real.sqrt (2 * (d - 1))) : ℝ) : ℂ) •
        ∑ j, ∑ l, (if j ≠ l then (e j * conj (e l)) •
          (ketbra (k2 j j) (sy j l) + ketbra (sy j l) (k2 l l)) else 0) +
      ((β ^ 2 / (2 * d * (d - 1)) : ℝ) : ℂ) •
        ∑ j, ∑ j', ∑ l, (if l ≠ j ∧ l ≠ j' then (e j * conj (e j')) • ketbra (sy j l) (sy l j') else 0)
    let off : ℝ := α * β / d * Real.sqrt (2 / (d - 1)) + β ^ 2 * (d - 2) / (2 * d * (d - 1))
    let R201 : Matrix (Fin d) (Fin d) ℂ :=
      ((1 / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (off : ℂ) • Matrix.of fun j k => if j ≠ k then e j * conj (e k) else 0
    let F : ℝ := 1 / d + α * β * Real.sqrt (2 * (d - 1)) / d + β ^ 2 * (d - 2) / (2 * d)
    ρ = R200 ∧ QAlgorithms.traceRight ρ = R201 ∧ QAlgorithms.traceLeft ρ = R201 ∧
    expect (QAlgorithms.traceRight ρ) ψ = (F : ℂ) ∧ expect (QAlgorithms.traceLeft ρ) ψ = (F : ℂ) := by sorry

end QCloneFan
