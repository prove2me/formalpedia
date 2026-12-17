-- Prove2me | Theorems.hex_4b.hex_bd.Thm_RealTsirelson_eq_119
-- name    : RealTsirelson.eq_119
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:53.152434+00:00
-- url     : https://prove2.me/theorems/4bbd715b-8349-5b5a-bca5-0b0d7627c2c5
-- title:
--   Equation (119) — $\Gamma(U)\in SO(2d)$ commutes with $J_d$, and $\det\Gamma(A)=|\det A|^2$ (corrected: $SO(d)\to SO(2d)$)
-- statement:
--   **Equation (119) (Section 4.1.2).** For every unitary $U\in U(d)$, the realification $\Gamma(U)=I\otimes\operatorname{Re}U+J\otimes\operatorname{Im}U$ is a special orthogonal matrix, $\Gamma(U)\in SO(2d)$, and commutes with $J_d=J\otimes 1_d$: $[J_d,\Gamma(U)]=0$. Moreover $\det\Gamma(A)=|\det A|^2$ for every $A\in M_d(\mathbb C)$ (the determinant identity used to verify it).
--
--   Differences from the source:
--   - correction: $\Gamma(U)\in SO(d)$ in (119) → $\Gamma(U)\in SO(2d)$; reason: typo: $\Gamma(U)$ is a $2d\times2d$ matrix, and the same paragraph ends "proving that $O(g)\in SO(2d)$" (p. 26)
--   - encoding: $U(d)$, $M_d(\mathbb C)$ → matrices indexed by an arbitrary finite type $\iota$ ($d=|\iota|$), real index `Fin 2 × ι`; reason: every $d$ is the cardinality of a finite type; $d=0$ gives empty matrices, for which both claims hold
-- source:
--   arXiv:2610.06767v1, Equation (119) (Section 4.1.2), p. 26

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT

open scoped Kronecker Matrix

namespace RealTsirelson

/-- **Equation (119)** (Section 4.1.2, arXiv:2610.06767v1, p. 26, `SO(d)` read `SO(2d)`). For every
unitary `U ∈ U(d)`, `Γ(U)` is special orthogonal, `Γ(U) ∈ SO(2d)`, and commutes with `J_d`; and
`det Γ(A) = |det A|²` for every `A ∈ M_d(ℂ)`. -/
theorem eq_119 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ U ∈ Matrix.unitaryGroup ι ℂ,
      RealQT.stdMap U ∈ Matrix.specialOrthogonalGroup (Fin 2 × ι) ℝ ∧
        Jd ι * RealQT.stdMap U = RealQT.stdMap U * Jd ι) ∧
    ∀ A : Matrix ι ι ℂ, (RealQT.stdMap A).det = Complex.normSq A.det := by sorry

end RealTsirelson
