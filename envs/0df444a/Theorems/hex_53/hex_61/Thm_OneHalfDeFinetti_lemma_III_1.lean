-- Prove2me | Theorems.hex_53.hex_61.Thm_OneHalfDeFinetti_lemma_III_1
-- name    : OneHalfDeFinetti.lemma_III_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:32.201084+00:00
-- url     : https://prove2.me/theorems/53619f4d-e901-5349-b993-0ee793cf8a42
-- title:
--   Lemma III.1: $f_k(r)=\sum_\lambda \dim V_\lambda\, s_\lambda(r)\,\rho^k_\lambda$
-- statement:
--   For every $r\in\mathrm{Spec}_d$ the twirled product state on $(\mathbb C^d)^{\otimes k}$ satisfies
--   $$f_k(r)=\sum_{\lambda\in\mathrm{Par}(k,d)}\dim V_\lambda\,s_\lambda(r)\,\rho^k_\lambda .$$
--
--   Differences from the source:
--   - encoding: Spec_d, the d-dimensional spectra → all probability vectors r ∈ ℝ^d in any order; reason: f_k(r) is invariant under permuting r (p. 11); same set of states
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Lemma III.1, p. 7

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

/-- **Lemma III.1** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 7). For `r ∈ Spec_d`, the twirled product state is
`f_k(r) = ∑_{λ ∈ Par(k,d)} dim V_λ · s_λ(r) · ρ^k_λ`. -/
theorem lemma_III_1 (d k : ℕ) (r : Fin d → ℝ) (hr : r ∈ Spec d) :
    twirledProduct d k r =
      ∑ la ∈ Par k d, ((((dimV la : ℝ) * schur d la r : ℝ)) : ℂ) • wernerExtreme d k la := by sorry

end OneHalfDeFinetti
