-- Prove2me | Theorems.hex_c1.hex_a2.Thm_QCloneFan_eq_168
-- name    : QCloneFan.eq_168
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:43.644481+00:00
-- url     : https://prove2.me/theorems/c1a2efac-ce61-5813-9861-6b708e6461ff
-- title:
--   Eqs. (165)-(168) — a map shrinking the four x/y eigenstates by η shrinks every equatorial qubit by η
-- statement:
--   Let `T` be a linear map on qubit operators that shrinks the four states `|±x⟩ = (|0⟩ ± |1⟩)/√2`, `|±y⟩ = (|0⟩ ± i|1⟩)/√2` by `η`: `T(|ψ⟩⟨ψ|) = η|ψ⟩⟨ψ| + (1 − η)I/2` (165)-(166). Then `T(I) = I`, and every x–y equatorial state `|ψ(φ)⟩ = (|0⟩ + e^{iφ}|1⟩)/√2` is shrunk by the same `η` (168).
--
--   Differences from the source:
--   - reading: "the four BB84 states" T acts on in (165)-(166) → the x and y eigenstates (|0⟩ ± |1⟩)/√2, (|0⟩ ± i|1⟩)/√2 = |ψ(0)⟩, |ψ(π)⟩, |ψ(π/2)⟩, |ψ(3π/2)⟩; reason: (165)-(167) use exactly these four states (the x–y equator)
--   - generalization: a completely positive map T with T(I) = I assumed → any ℂ-linear T; T(I) = I is a conclusion; reason: T(I) = T(|+x⟩⟨+x|) + T(|−x⟩⟨−x|) = I follows from (165); complete positivity is not used
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.D, Eqs. (165)-(168), p. 41

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.D, Eqs. (165)-(168)** (arXiv:1301.2956v4, pp. 41-42). Let `T` be a linear map on qubit
operators that shrinks the four states `|±x⟩ = (|0⟩ ± |1⟩)/√2`, `|±y⟩ = (|0⟩ ± i|1⟩)/√2` by `η`:
`T(|ψ⟩⟨ψ|) = η|ψ⟩⟨ψ| + (1 − η)I/2` (165)-(166). Then `T(I) = I`, and every x–y equatorial state
`|ψ(φ)⟩ = (|0⟩ + e^{iφ}|1⟩)/√2` is shrunk by the same `η` (168). -/
theorem eq_168 (T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ)
    (hT : ∀ φ ∈ ({0, Real.pi, Real.pi / 2, 3 * Real.pi / 2} : Set ℝ),
      T (ketbra (equator φ) (equator φ)) = (η : ℂ) • ketbra (equator φ) (equator φ) +
        (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    T 1 = 1 ∧
    ∀ φ : ℝ, T (ketbra (equator φ) (equator φ)) = (η : ℂ) • ketbra (equator φ) (equator φ) +
        (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by sorry

end QCloneFan
