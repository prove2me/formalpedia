-- Prove2me | Theorems.hex_64.hex_db.Thm_IncoherentPurity_Adaptive_povm_second_moment
-- name    : IncoherentPurity.Adaptive.povm_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:57:00.391814+00:00
-- url     : https://prove2.me/theorems/64dbef0c-ecb7-5523-b8c4-52b278c31290
-- title:
--   Pointwise second-moment bound for a measurement outcome
-- statement:
--   **Pointwise second-moment bound for a measurement outcome.**
--
--   Let $(B_j)$ be an orthonormal basis of the traceless Hermitian $d\times d$ matrices, and write $M_u=\sum_ju_jB_j$. Let $z$ satisfy
--   $$I+M_z\succeq0,$$
--   that is, $I+M_z=d\sigma$ for a density matrix $\sigma$. Then for every $u$,
--   $$\langle u,z\rangle^2\le d\Bigl(|u|^2+\sum_jz_j\operatorname{Re}\operatorname{tr}\bigl(B_jM_u^2\bigr)\Bigr).$$
--
--   The right-hand side is affine in $z$. If $z$ is a conditionally centred increment, taking conditional expectations therefore gives $\mathbb E[\langle u,z\rangle^2\mid\text{past}]\le d|u|^2$. This is the general-POVM form of the inequality $(x^\dagger Hx)^2\le x^\dagger H^2x$ used by Chen–Huang–Li–Liu.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, proof of Claim 6.10 (p.17), inequality (x^dagger H x)^2 <= x^dagger H^2 x, general POVM form

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Pointwise form of the second-moment bound in the proof of CLHL22 Claim 6.10 (p.17,
`(x†Hx)² ≤ x†H²x`), for a general density `σ` with `dσ = I + Σ zⱼBⱼ`:
`⟨u,z⟩² = (d tr(H_u σ))² ≤ d² tr(H_u² σ) = d (|u|² + Σⱼ zⱼ tr(Bⱼ H_u²))`.
Taking conditional expectations of the linear right-hand side under centering gives
`E[⟨u,z⟩² | past] ≤ d |u|²`. -/
theorem povm_second_moment {d : ℕ} (E : Encoding d) (u z : Vec (gaussDim d))
    (hz : ((1 : Op d) + perturbation E z).PosSemidef) :
  dot u z ^ 2 ≤ (d : ℝ) * (normSq u +
    dot (fun i => (E.basis i * (perturbation E u * perturbation E u)).trace.re) z) := by
  sorry

end IncoherentPurity.Adaptive
