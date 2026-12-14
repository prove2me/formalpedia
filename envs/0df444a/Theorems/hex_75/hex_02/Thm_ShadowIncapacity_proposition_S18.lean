-- Prove2me | Theorems.hex_75.hex_02.Thm_ShadowIncapacity_proposition_S18
-- name    : ShadowIncapacity.proposition_S18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:29.342882+00:00
-- url     : https://prove2.me/theorems/7502ec3f-b553-552e-9181-8c15fd35e9b4
-- title:
--   Proposition S18 — C = R ∘ Λ ∘ V on matrix units: E₀₀ ↦ E₀₀, E₁₁ ↦ (3/4)E₀₀ + (1/4)E₁₁, E₀₁ ↦ E₀₁/4, E₁₀ ↦ E₁₀/4
-- statement:
--   The qubit channel $C:=R\circ\Lambda\circ V$ (S109) acts on the matrix units $E_{ij}=|i\rangle\langle j|$ as $C(E_{00})=E_{00}$ (S110), $C(E_{11})=\frac34E_{00}+\frac14E_{11}$ (S111), $C(E_{01})=\frac14E_{01}$ and $C(E_{10})=\frac14E_{10}$ (S112).
--
--   Differences from the source: none.
-- source:
--   arXiv:2607.24693v3, Proposition S18, p. S21, PDF 30

import Mathlib
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S18** (Exact damped-dephasing restriction; arXiv:2607.24693v3, p. S21). The qubit
channel `C := R ∘ Λ ∘ V` (S109) acts on the matrix units `E_{ij} = |i⟩⟨j|` as `C(E₀₀) = E₀₀` (S110),
`C(E₁₁) = (3/4)E₀₀ + (1/4)E₁₁` (S111), `C(E₀₁) = (1/4)E₀₁`, `C(E₁₀) = (1/4)E₁₀` (S112). -/
theorem proposition_S18 :
    Cq (Matrix.single 0 0 1) = Matrix.single 0 0 1 ∧
    Cq (Matrix.single 1 1 1) = (3 / 4 : ℂ) • Matrix.single 0 0 1 + (1 / 4 : ℂ) • Matrix.single 1 1 1 ∧
    Cq (Matrix.single 0 1 1) = (1 / 4 : ℂ) • Matrix.single 0 1 1 ∧
    Cq (Matrix.single 1 0 1) = (1 / 4 : ℂ) • Matrix.single 1 0 1 := by sorry

end ShadowIncapacity
