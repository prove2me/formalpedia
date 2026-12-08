-- Prove2me | Theorems.hex_c2.hex_42.Thm_OneHalfDeFinetti_theorem_II_8_prime
-- name    : OneHalfDeFinetti.theorem_II_8_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:44.374613+00:00
-- url     : https://prove2.me/theorems/c242cdab-1f73-5548-97f9-21ee15c54620
-- title:
--   Theorem II.8′ (corrected: Bose symmetry $(1_A\otimes\pi)\xi^{An}=\xi^{An}$, target set $\mathcal P^k(H_A,\mathbb C^d)$)
-- statement:
--   Let $H_A=\mathbb C^a$, $d\ge1$, $k\le n$ and $\xi^{An}$ a state on $H_A\otimes(\mathbb C^d)^{\otimes n}$ that is Bose-symmetric relative to $H_A$: $(1_A\otimes\pi)\xi^{An}=\xi^{An}$ for all $\pi\in S_n$. Then $\xi^{Ak}=\operatorname{tr}_{n-k}\xi^{An}$ is within $2dk/n$ ($\tfrac12\|\cdot\|_1$) of $\mathcal P^k(H_A,\mathbb C^d)$.
--
--   Differences from the source:
--   - correction: Bose-symmetric relative to H_A: (1_A ⊗ π)ξ^{An} = ξ^n (p. 6) → (1_A ⊗ π)ξ^{An} = ξ^{An}; reason: notation: the printed sides act on H_A ⊗ H^{⊗n} and H^{⊗n}; the intended condition is the relative analogue of πξ^n = ξ^n (p. 4), as for relative permutation-invariance (p. 5)
--   - correction: ξ^{Ak} is ε-close to P^k(H_A ⊗ C^d) → ξ^{Ak} is ε-close to P^k(H_A, C^d) (PkRel); reason: notation: P^k(H_A ⊗ C^d) would consist of states on (H_A ⊗ C^d)^{⊗k}, not on H_A ⊗ (C^d)^{⊗k} where ξ^{Ak} lives; Definition II.6′ and Theorem II.7′ use P^k(H_A, C^d)
--   - reading: H_A an unspecified Hilbert space → H_A = C^a for an arbitrary finite a; reason: the paper works with density operators on finite-dimensional systems throughout and needs K_A ≅ H_A; an infinite-dimensional H_A would need trace-class operators the paper never introduces
--   - encoding: P^k(H_A, C^d) defined with probability measures → convex hull of the generating set (PkRel); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: C^d, d unspecified → hypothesis 0 < d; reason: C^0 carries no states; at d = 0 (n = k = 0) the set P^k(C^0) is empty, so only this undefined case is excluded
-- source:
--   arXiv:quant-ph/0602130v4, Theorem II.8′, p. 6

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem II.8′** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 6; corrected notation). For a state `ξ^{An}` on `H_A ⊗ (ℂ^d)^{⊗n}` (`H_A = ℂ^a`)
that is Bose-symmetric relative to `H_A` (`(1_A ⊗ π) ξ^{An} = ξ^{An}`) and `k ≤ n`, `ξ^{Ak} = tr_{n−k} ξ^{An}` is
within `2dk/n` (half trace norm) of `P^k(H_A, ℂ^d)`. -/
theorem theorem_II_8_prime (a d n k : ℕ) (hd : 0 < d) (hkn : k ≤ n)
    (ξ : Matrix (Fin a × (Fin n → Fin d)) (Fin a × (Fin n → Fin d)) ℂ)
    (hξ : WildeQIT.IsDensityOperator ξ) (hbose : IsBoseSymmetricRel ξ) :
    ∃ τ ∈ PkRel (Fin a) (Fin d) k, tdist (marginalA k ξ) τ ≤ 2 * (d : ℝ) * (k : ℝ) / (n : ℝ) := by sorry

end OneHalfDeFinetti
