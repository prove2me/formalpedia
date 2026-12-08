-- Prove2me | Theorems.hex_6d.hex_e7.Thm_OneHalfDeFinetti_lemma_III_3
-- name    : OneHalfDeFinetti.lemma_III_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:39.433554+00:00
-- url     : https://prove2.me/theorems/6de7dea8-6fe1-558d-844e-371cbf8be9e3
-- title:
--   Lemma III.3: $\operatorname{tr}((P_\mu\otimes P_\nu)P_\lambda)=c^\lambda_{\mu\nu}\dim U^d_\lambda\dim V_\mu\dim V_\nu$
-- statement:
--   For $\lambda\in\mathrm{Par}(k+m,d)$, $\mu\in\mathrm{Par}(k,d)$, $\nu\in\mathrm{Par}(m,d)$, with $P_\mu$ acting on the first $k$ and $P_\nu$ on the last $m$ sites of $(\mathbb C^d)^{\otimes(k+m)}$,
--   $$\operatorname{tr}\big((P_\mu\otimes P_\nu)P_\lambda\big)=c^\lambda_{\mu\nu}\,\dim U^d_\lambda\,\dim V_\mu\,\dim V_\nu .$$
--
--   Differences from the source:
--   - encoding: µ ∈ Par(k, d), ν ∈ Par(n − k, d), λ ∈ Par(n, d) → n = k + m with ν ∈ Par(m, d); reason: avoids natural-number subtraction; same instances
--   - encoding: c^λ_{µν} the multiplicity of U^d_λ in U^d_µ ⊗ U^d_ν (19) → lrCoeff: the number of Littlewood–Richardson tableaux of shape λ/µ and content ν (0 unless µ ⊆ λ); reason: the Littlewood–Richardson rule gives this multiplicity for diagrams with at most d rows; same number
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Lemma III.3, p. 8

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

/-- **Lemma III.3** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 8). For `λ ∈ Par(k+m, d)`, `µ ∈ Par(k, d)`, `ν ∈ Par(m, d)` (`n = k + m`),
`tr((P_µ ⊗ P_ν) P_λ) = c^λ_{µν} · dim U^d_λ · dim V_µ · dim V_ν`, `P_µ` acting on the first `k` and `P_ν` on the last `m`
sites. -/
theorem lemma_III_3 (d k m : ℕ) (la mu nu : Fin d → ℕ) (hla : la ∈ Par (k + m) d)
    (hmu : mu ∈ Par k d) (hnu : nu ∈ Par m d) :
    (kronSites (isoProj d k mu) (isoProj d m nu) * isoProj d (k + m) la).trace =
      ((lrCoeff d la mu nu * dimU d la * dimV mu * dimV nu : ℕ) : ℂ) := by sorry

end OneHalfDeFinetti
