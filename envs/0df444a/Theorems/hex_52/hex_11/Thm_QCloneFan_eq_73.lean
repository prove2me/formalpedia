-- Prove2me | Theorems.hex_52.hex_11.Thm_QCloneFan_eq_73
-- name    : QCloneFan.eq_73
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:50.847261+00:00
-- url     : https://prove2.me/theorems/52115347-1f5e-5e16-9d39-a77947bbbb7b
-- title:
--   Eqs. (72)-(73) — asymmetric cloner: F_A = 1 − b²/2, F_B = 1 − a²/2, satisfying (71)
-- statement:
--   For real `a, b` with `a² + ab + b² = 1` and every qubit `ψ`, the output `a|ψ⟩_A|Φ⁺⟩_{BR} + b|ψ⟩_B|Φ⁺⟩_{AR}` of (72) is a unit vector whose reductions are `ρ_{A,B} = F_{A,B}|ψ⟩⟨ψ| + (1 − F_{A,B})|ψ⊥⟩⟨ψ⊥|` with (73) `F_A = 1 − b²/2`, `F_B = 1 − a²/2`, and these satisfy (71), `√((1 − F_A)(1 − F_B)) ≥ F_A + F_B − 3/2`.
--
--   Differences from the source:
--   - encoding: the transformation (72) → its right-hand side a|ψ⟩_A|Φ⁺⟩_{BR} + b|ψ⟩_B|Φ⁺⟩_{AR}, registers ((A, B), R), with its normalization as a conclusion; reason: the input-side resource state only fixes this output; a² + ab + b² = 1 is its normalization (p. 22)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.C, Eqs. (72)-(73), p. 22

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.C, Eqs. (72)-(73)** (arXiv:1301.2956v4, p. 22; Bužek, Hillery and Bednik). For real
`a, b` with `a² + ab + b² = 1` and every qubit `ψ`, the output `a|ψ⟩_A|Φ⁺⟩_{BR} + b|ψ⟩_B|Φ⁺⟩_{AR}` of
(72) is a unit vector whose reductions are `ρ_{A,B} = F_{A,B}|ψ⟩⟨ψ| + (1 − F_{A,B})|ψ⊥⟩⟨ψ⊥|` with
(73) `F_A = 1 − b²/2`, `F_B = 1 − a²/2`, and these satisfy (71),
`√((1 − F_A)(1 − F_B)) ≥ F_A + F_B − 3/2`. -/
theorem eq_73 (a b : ℝ) (hab : a ^ 2 + a * b + b ^ 2 = 1) (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let v := asymOut a b ψ
    let FA : ℝ := 1 - b ^ 2 / 2
    let FB : ℝ := 1 - a ^ 2 / 2
    IsUnitVec v ∧
    QAlgorithms.traceRight (QAlgorithms.traceRight (ketbra v v)) =
      (FA : ℂ) • ketbra ψ ψ + ((1 - FA : ℝ) : ℂ) • ketbra (perpQubit ψ) (perpQubit ψ) ∧
    QAlgorithms.traceLeft (QAlgorithms.traceRight (ketbra v v)) =
      (FB : ℂ) • ketbra ψ ψ + ((1 - FB : ℝ) : ℂ) • ketbra (perpQubit ψ) (perpQubit ψ) ∧
    Real.sqrt ((1 - FA) * (1 - FB)) ≥ FA + FB - 3 / 2 := by sorry

end QCloneFan
