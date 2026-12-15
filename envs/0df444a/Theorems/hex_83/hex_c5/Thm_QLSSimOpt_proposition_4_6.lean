-- Prove2me | Theorems.hex_83.hex_c5.Thm_QLSSimOpt_proposition_4_6
-- name    : QLSSimOpt.proposition_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:11.430273+00:00
-- url     : https://prove2.me/theorems/83c57502-6d0c-575d-b7e9-e520b0ce68e2
-- title:
--   Proposition 4.6 — the fractional-linear transducer B_r(I ⊕ U) has unitary action (U − rI)(I − rU)⁻¹ with catalyst √(1−r²)(I − rU)⁻¹ξ
-- statement:
--   Let $U$ be a unitary on a finite-dimensional space and $r\in(-1,1)$. Then $I-rU$ is invertible, $(U-rI)(I-rU)^{-1}$ is unitary, $B_r=\begin{pmatrix}-rI&\sqrt{1-r^2}I\\\sqrt{1-r^2}I&rI\end{pmatrix}$ (19) is unitary, and for every $\xi$ the private vector $q=\sqrt{1-r^2}(I-rU)^{-1}\xi$ satisfies $B_r(I\oplus U)(\xi\oplus q)=(U-rI)(I-rU)^{-1}\xi\oplus q$ (20).
--
--   Differences from the source:
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - encoding: "the canonical transducer B_r(I ⊕ U) has unitary transduction action (U − rI)(I − rU)⁻¹" → unitarity of (U − rI)(I − rU)⁻¹ and of B_r, and the catalyst identity (20) for every ξ; reason: the action is defined relationally through catalysts (Definition 2.6); (20) for every ξ is exactly that, and the well-definedness of [BJY24, Theorem 5.1] is not assumed
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 4.6, p. 16

import Mathlib
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 4.6 (fractional-linear transducer), arXiv:2609.33686v1, p. 16. For a unitary `U` on a
finite-dimensional space and `r ∈ (−1, 1)`: `I − rU` is invertible, the transduction action
`(U − rI)(I − rU)⁻¹` is unitary, `B_r` of (19) is unitary, and for every `ξ` the private vector
`q = √(1−r²)(I − rU)⁻¹ξ` is a catalyst: `B_r(I ⊕ U)(ξ ⊕ q) = (U − rI)(I − rU)⁻¹ξ ⊕ q` (20). -/
theorem proposition_4_6 {γ : Type*} [Fintype γ] [DecidableEq γ] (U : Matrix γ γ ℂ) (r : ℝ)
    (hU : U ∈ Matrix.unitaryGroup γ ℂ) (hr1 : -1 < r) (hr2 : r < 1) :
    IsUnit (1 - (r : ℂ) • U) ∧
    (U - (r : ℂ) • 1) * (1 - (r : ℂ) • U)⁻¹ ∈ Matrix.unitaryGroup γ ℂ ∧
    fracB (γ := γ) r ∈ Matrix.unitaryGroup (Fin 2 × γ) ℂ ∧
    ∀ ξ : EuclideanSpace ℂ γ,
      act (fracB r * privOracle U) (embed2 ξ (prepQ r U ξ)) =
        embed2 (prepPsi r U ξ) (prepQ r U ξ) := by sorry

end QLSSimOpt
