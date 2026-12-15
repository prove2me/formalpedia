-- Prove2me | Theorems.hex_b7.hex_ed.Thm_QCloneFan_eq_174
-- name    : QCloneFan.eq_174
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:50.278487+00:00
-- url     : https://prove2.me/theorems/b7ed52bb-f3f2-53ff-a4de-03b31ff75f12
-- title:
--   Eqs. (169)-(174) — Niu–Griffiths economic cloner: F_A = (1+cos η)/2, F_B = (1+sin η)/2; 1/2 + 1/√8 > 5/6
-- statement:
--   The economic cloner (169) `|0⟩|0⟩ ↦ |00⟩`, `|1⟩|0⟩ ↦ cos η|10⟩ + sin η|01⟩` (`η ∈ [0, π/2]`) maps the equatorial qubit `|ψ(φ)⟩|0⟩` to (170) `(|00⟩ + cos η e^{iφ}|10⟩ + sin η e^{iφ}|01⟩)/√2`; the fidelities of the two outputs (171) are (172) `F_A = (1 + cos η)/2` and (173) `F_B = (1 + sin η)/2` for every `φ`; the symmetric case `η = π/4` gives `1/2 + 1/√8`, and (174) `1/2 + 1/√8 > 5/6`.
--
--   Differences from the source:
--   - encoding: (169) and its action (170) → the linear map on |0⟩|0⟩, |1⟩|0⟩ applied to |ψ(φ)⟩|0⟩; A = first qubit, B = second; reason: as in (170)-(171)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.D, Eqs. (169)-(174), p. 42

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.D, Eqs. (169)-(174)** (arXiv:1301.2956v4, p. 42; Niu and Griffiths). The economic cloner
(169) `|0⟩|0⟩ ↦ |00⟩`, `|1⟩|0⟩ ↦ cos η|10⟩ + sin η|01⟩` (`η ∈ [0, π/2]`) maps the equatorial qubit
`|ψ(φ)⟩|0⟩` to (170) `(|00⟩ + cos η e^{iφ}|10⟩ + sin η e^{iφ}|01⟩)/√2`; the fidelities of the two
outputs (171) are (172) `F_A = (1 + cos η)/2` and (173) `F_B = (1 + sin η)/2` for every `φ`; the
symmetric case `η = π/4` gives `1/2 + 1/√8`, and (174) `1/2 + 1/√8 > 5/6`. -/
theorem eq_174 (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ Real.pi / 2) (φ : ℝ) :
    let img : Fin 2 → Fin 2 × Fin 2 → ℂ := fun j p =>
      if j = 0 then (if p = (0, 0) then 1 else 0)
      else (if p = (1, 0) then (Real.cos η : ℂ) else 0) + (if p = (0, 1) then (Real.sin η : ℂ) else 0)
    let v : Fin 2 × Fin 2 → ℂ := fun p => ∑ j, equator φ j * img j p
    v = (fun p => (1 / Real.sqrt 2 : ℂ) * ((if p = (0, 0) then 1 else 0) +
        (Real.cos η : ℂ) * Complex.exp (φ * Complex.I) * (if p = (1, 0) then 1 else 0) +
        (Real.sin η : ℂ) * Complex.exp (φ * Complex.I) * (if p = (0, 1) then 1 else 0))) ∧
    expect (QAlgorithms.traceRight (ketbra v v)) (equator φ) = (((1 + Real.cos η) / 2 : ℝ) : ℂ) ∧
    expect (QAlgorithms.traceLeft (ketbra v v)) (equator φ) = (((1 + Real.sin η) / 2 : ℝ) : ℂ) ∧
    (η = Real.pi / 4 → (1 + Real.cos η) / 2 = 1 / 2 + 1 / Real.sqrt 8) ∧
    1 / 2 + 1 / Real.sqrt 8 > 5 / 6 := by sorry

end QCloneFan
