-- Prove2me | Theorems.hex_c2.hex_63.Thm_OneHalfDeFinetti_theorem_III_7
-- name    : OneHalfDeFinetti.theorem_III_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:51.829931+00:00
-- url     : https://prove2.me/theorems/c26355f9-0251-59b6-b830-f474946bba9c
-- title:
--   Theorem III.7: $\|\operatorname{tr}_{n-k}\rho^n_\lambda-f_k(\bar\lambda)\|\le\frac34\frac{k(k-1)}{\lambda_\ell}+O(\frac{k^4}{\lambda_\ell^2})$ with a $d$-independent constant
-- statement:
--   There is an absolute constant $C$ such that for all $d$, all $n\ge1$, all $k\le n$ and all $\lambda\in\mathrm{Par}(n,d)$, with $\bar\lambda=(\lambda_1/n,\dots,\lambda_d/n)$ and $\lambda_\ell$ the smallest non-zero row of $\lambda$,
--   $$\tfrac12\big\|\operatorname{tr}_{n-k}\rho^n_\lambda-f_k(\bar\lambda)\big\|_1\le\frac34\cdot\frac{k(k-1)}{\lambda_\ell}+C\,\frac{k^4}{\lambda_\ell^2}.$$
--
--   Differences from the source:
--   - reading: O(k⁴/λ_ℓ²), "d does not appear … nor in the order term" → C·k⁴/λ_ℓ² with one constant C for all d, n, k, λ; reason: the paper shows every parameter and says the O-term is independent of d; the uniform reading is the statement the proof gives (termwise bounds with C ≥ 1 cover k(k−1) > λ_ℓ, where the right side exceeds 1)
--   - encoding: λ ∈ Par(n, d) with a smallest non-zero row λ_ℓ → hypothesis 1 ≤ n; reason: λ_ℓ does not exist for the empty diagram (n = 0)
--   - encoding: k ≤ n implicit in tr_{n−k} → explicit hypothesis k ≤ n; reason: tr_{n−k} is only defined for k ≤ n
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Theorem III.7, p. 9

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem III.7** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 9). There is an absolute constant `C` such that for all `d`, `n ≥ 1`, `k ≤ n` and
`λ ∈ Par(n, d)`, with `λ̄ = (λ₁/n, …, λ_d/n)` and `λ_ℓ` the smallest non-zero row of `λ`,
`‖tr_{n−k} ρ^n_λ − f_k(λ̄)‖ ≤ (3/4) k(k−1)/λ_ℓ + C k⁴/λ_ℓ²` (half trace norm). -/
theorem theorem_III_7 :
    ∃ C : ℝ, ∀ (d n k : ℕ), 1 ≤ n → k ≤ n → ∀ la ∈ Par n d,
      tdist (marginal k (wernerExtreme d n la)) (twirledProduct d k (fun i => (la i : ℝ) / (n : ℝ))) ≤
        (3 / 4 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / (lamMin la : ℝ) +
          C * (k : ℝ) ^ 4 / (lamMin la : ℝ) ^ 2 := by sorry

end OneHalfDeFinetti
