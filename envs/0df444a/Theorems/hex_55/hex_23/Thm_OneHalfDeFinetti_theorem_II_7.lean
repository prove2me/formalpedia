-- Prove2me | Theorems.hex_55.hex_23.Thm_OneHalfDeFinetti_theorem_II_7
-- name    : OneHalfDeFinetti.theorem_II_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:43.314548+00:00
-- url     : https://prove2.me/theorems/5523f986-52a3-54e1-b89f-0c9e33cbad2b
-- title:
--   Theorem II.7: marginals of permutation-invariant states are $2d^2k/n$-close to $\mathcal P^k(\mathbb C^d)$
-- statement:
--   Let $d\ge1$, $k\le n$ and $\xi^n$ a permutation-invariant density operator on $(\mathbb C^d)^{\otimes n}$ ($\pi\xi^n\pi^\dagger=\xi^n$ for all $\pi\in S_n$). Then $\xi^k=\operatorname{tr}_{n-k}\xi^n$ is $\varepsilon$-close to $\mathcal P^k(\mathbb C^d)=\operatorname{conv}\{\sigma^{\otimes k}:\sigma\text{ a state}\}$ for $\varepsilon=2d^2k/n$: some $\tau\in\mathcal P^k(\mathbb C^d)$ has $\tfrac12\|\xi^k-\tau\|_1\le 2d^2k/n$.
--
--   Differences from the source:
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: C^d, d unspecified → hypothesis 0 < d; reason: C^0 carries no states; at d = 0 (n = k = 0) the set P^k(C^0) is empty, so only this undefined case is excluded
-- source:
--   arXiv:quant-ph/0602130v4, Theorem II.7, p. 4

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem II.7** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 4). For a permutation-invariant density operator `ξ^n` on `(ℂ^d)^{⊗n}` and `k ≤ n`,
the marginal `ξ^k = tr_{n−k} ξ^n` (first `k` sites kept) is within trace distance `½‖·‖₁ ≤ 2d²k/n` of some state in
`P^k(ℂ^d)` (convex combinations of `σ^{⊗k}`). -/
theorem theorem_II_7 (d n k : ℕ) (hd : 0 < d) (hkn : k ≤ n)
    (ξ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hξ : WildeQIT.IsDensityOperator ξ)
    (hsym : IsPermInvariant ξ) :
    ∃ τ ∈ tensorPowMix (Fin d) k, tdist (marginal k ξ) τ ≤ 2 * (d : ℝ) ^ 2 * (k : ℝ) / (n : ℝ) := by sorry

end OneHalfDeFinetti
