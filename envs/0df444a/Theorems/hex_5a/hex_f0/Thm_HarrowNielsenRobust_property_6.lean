-- Prove2me | Theorems.hex_5a.hex_f0.Thm_HarrowNielsenRobust_property_6
-- name    : HarrowNielsenRobust.property_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:02.113146+00:00
-- url     : https://prove2.me/theorems/5af0b842-9437-543b-8916-a59e5f720a63
-- title:
--   Property 6 (Reduction, p. 10) — $R_r^{A:B}(\mathcal E)\le R_r^{A:BC}(\mathcal F)$ for $\mathcal E(\rho)=\operatorname{tr}_C[\mathcal F(\rho\otimes\sigma_C)]$
-- statement:
--   Suppose a trace-preserving quantum operation $\mathcal E$ on $AB$ is obtained from a trace-preserving quantum operation $\mathcal F$ on $ABC$ as $\mathcal E(\rho_{AB})=\operatorname{tr}_C[\mathcal F(\rho_{AB}\otimes\sigma_C)]$ (Eq. (57)) for a fixed state $\sigma_C$. Then $R_r^{A:B}(\mathcal E)\le R_r^{A:BC}(\mathcal F)$.
--
--   Differences from the source:
--   - encoding: systems A, B, C; ABC with the A : BC cut → index types a, b, c (nonempty); ABC written as a × (b × c); E = reduceMap F σ; reason: same operator spaces, reassociated
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Property 6 (Reduction, p. 10), p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Property 6 (reduction), Eq. (57), arXiv:quant-ph/0301108v1, p. 10. If a trace-preserving
quantum operation `E` on `AB` is obtained from a trace-preserving quantum operation `F` on `ABC` as
`E(ρ_{AB}) = tr_C[F(ρ_{AB} ⊗ σ_C)]` for a fixed state `σ_C`, then `R_r^{A:B}(E) ≤ R_r^{A:BC}(F)`. -/
theorem property_6 {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Nonempty a] [Nonempty b] [Nonempty c]
    (F : MatrixMap (a × (b × c)) (a × (b × c)) ℂ) (hF : IsChannel F)
    (σ : Matrix c c ℂ) (hσ : IsDensity σ) :
    randomRob (reduceMap F σ) ≤ randomRob F := by sorry

end HarrowNielsenRobust
