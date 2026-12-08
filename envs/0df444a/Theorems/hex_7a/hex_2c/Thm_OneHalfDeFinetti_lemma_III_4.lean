-- Prove2me | Theorems.hex_7a.hex_2c.Thm_OneHalfDeFinetti_lemma_III_4
-- name    : OneHalfDeFinetti.lemma_III_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:51.858056+00:00
-- url     : https://prove2.me/theorems/7a2c1084-59fd-5b7b-bb34-55a6ada196b2
-- title:
--   Lemma III.4: $\operatorname{tr}_{n-k}P_\lambda=\dim U^d_\lambda\sum_{\mu\nu}c^\lambda_{\mu\nu}\frac{\dim V_\nu}{\dim U^d_\mu}P_\mu$
-- statement:
--   For $\lambda\in\mathrm{Par}(k+m,d)$ ($n=k+m$),
--   $$\operatorname{tr}_{n-k}P_\lambda=\dim U^d_\lambda\sum_{\mu\in\mathrm{Par}(k,d)}\sum_{\nu\in\mathrm{Par}(m,d)}c^\lambda_{\mu\nu}\frac{\dim V_\nu}{\dim U^d_\mu}P_\mu .$$
--
--   Differences from the source:
--   - encoding: ν ∈ Par(n − k, d) → n = k + m with ν ∈ Par(m, d); reason: avoids natural-number subtraction; same instances
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: c^λ_{µν} the multiplicity of U^d_λ in U^d_µ ⊗ U^d_ν → lrCoeff (Littlewood–Richardson rule); reason: same number for diagrams with at most d rows
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Lemma III.4, p. 8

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

/-- **Lemma III.4** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 8). For `λ ∈ Par(k+m, d)` (`n = k + m`),
`tr_{n−k} P_λ = dim U^d_λ ∑_{µ ∈ Par(k,d)} ∑_{ν ∈ Par(m,d)} c^λ_{µν} (dim V_ν / dim U^d_µ) P_µ`. -/
theorem lemma_III_4 (d k m : ℕ) (la : Fin d → ℕ) (hla : la ∈ Par (k + m) d) :
    marginal k (isoProj d (k + m) la) =
      ∑ mu ∈ Par k d, ∑ nu ∈ Par m d,
        (((((dimU d la * lrCoeff d la mu nu * dimV nu : ℕ) : ℝ) / (dimU d mu : ℝ) : ℝ)) : ℂ) •
          isoProj d k mu := by sorry

end OneHalfDeFinetti
