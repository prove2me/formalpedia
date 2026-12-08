-- Prove2me | Theorems.hex_b5.hex_56.Thm_OneHalfDeFinetti_theorem_II_8
-- name    : OneHalfDeFinetti.theorem_II_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:38.874531+00:00
-- url     : https://prove2.me/theorems/b556876a-d083-5ffe-8997-5a81ee447f37
-- title:
--   Theorem II.8: marginals of Bose-symmetric states are $2dk/n$-close to $\mathcal P^{(k)}(\mathbb C^d)$
-- statement:
--   Let $d\ge1$, $k\le n$ and $\xi^n$ a Bose-symmetric state on $(\mathbb C^d)^{\otimes n}$ ($\pi\xi^n=\xi^n$ for all $\pi\in S_n$). Then $\xi^k=\operatorname{tr}_{n-k}\xi^n$ is $2dk/n$-close to $\mathcal P^{(k)}(\mathbb C^d)$ in the distance $\tfrac12\|\cdot\|_1$.
--
--   Differences from the source:
--   - encoding: P^(k)(C^d) defined with probability measures → convex hull of the generating set (hartreeT); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: C^d, d unspecified → hypothesis 0 < d; reason: C^0 carries no states; at d = 0 (n = k = 0) the set P^k(C^0) is empty, so only this undefined case is excluded
-- source:
--   arXiv:quant-ph/0602130v4, Theorem II.8, p. 4

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem II.8** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 4). For a Bose-symmetric state `ξ^n` on `(ℂ^d)^{⊗n}` (`π ξ^n = ξ^n` for all `π`) and
`k ≤ n`, `tr_{n−k} ξ^n` is within `2dk/n` (half trace norm) of `P^{(k)}(ℂ^d)`. -/
theorem theorem_II_8 (d n k : ℕ) (hd : 0 < d) (hkn : k ≤ n)
    (ξ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hξ : WildeQIT.IsDensityOperator ξ)
    (hbose : IsBoseSymmetric ξ) :
    ∃ τ ∈ hartreeT (Fin d) k, tdist (marginal k ξ) τ ≤ 2 * (d : ℝ) * (k : ℝ) / (n : ℝ) := by sorry

end OneHalfDeFinetti
