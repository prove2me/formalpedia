-- Prove2me | Theorems.hex_53.hex_72.Thm_QCloneFan_eq_121
-- name    : QCloneFan.eq_121
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:12:46.259584+00:00
-- url     : https://prove2.me/theorems/53721ee2-70f1-591c-bfc8-de1c1a5803c6
-- title:
--   Eqs. (120)-(121) — the 2 → M mixed-state cloner has shrinking factor (M+2)/(2M)
-- statement:
--   For every `M ≥ 2` (`M = K + 2`) the `2 → M` transformation (120) with the coefficients (121), extended linearly to the two-qubit space, is an isometry, and for every qubit density matrix `ρ` every single-qubit reduction of its output on `ρ ⊗ ρ` is `ηρ + (1 − η)I/2` with `η = (M+2)/(2M)` (the pure-state value `2F − 1` of (59) at `d = 2`, `N = 2`).
--
--   Differences from the source:
--   - reading: components of |m,n~⟩ → increasing binary order, as in eq_119; reason: the order of the example on p. 28
--   - reading: the 2 → M transformation (120) → linear extension, an isometry (clause); reason: as in eq_119
--   - reading: "the shrinking factor leads to previous results (59)" → η = (M+2)/(2M) = 2F − 1 for F of (59) at d = 2, N = 2; reason: the value of (59); "hence it is optimal" rests on the quoted pure-state optimality and is not stated
--   - encoding: M ≥ 2 → M = K + 2; reason: no natural-number subtraction
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.F, Eqs. (120)-(121), p. 29

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.F, Eqs. (120)-(121)** (arXiv:1301.2956v4, p. 29; Fan et al.). For every `M ≥ 2`
(`M = K + 2`) the `2 → M` transformation (120) with the coefficients (121), extended linearly to
the two-qubit space, is an isometry, and for every qubit density matrix `ρ` every single-qubit
reduction of its output on `ρ ⊗ ρ` is `ηρ + (1 − η)I/2` with `η = (M+2)/(2M)` (the pure-state value
`2F − 1` of (59) at `d = 2`, `N = 2`). -/
theorem eq_121 (K : ℕ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    let M : ℝ := K + 2
    let η : ℝ := (M + 2) / (2 * M)
    (mixCloner K)ᴴ * mixCloner K = 1 ∧
    ∀ i : Fin (K + 2),
      siteReduce i (QAlgorithms.traceRight (mixCloner K * (ρ ⊗ₖ ρ) * (mixCloner K)ᴴ)) =
        (η : ℂ) • ρ + (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by sorry

end QCloneFan
