-- Prove2me | Theorems.hex_97.hex_f0.Thm_OneHalfDeFinetti_lemma_II_5
-- name    : OneHalfDeFinetti.lemma_II_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:45.341094+00:00
-- url     : https://prove2.me/theorems/97f00581-3f8a-5fe2-a7d5-dc03d70c62f5
-- title:
--   Lemma II.5: permutation-invariant states have symmetric purifications in $\mathrm{Sym}^n(K\otimes H)$
-- statement:
--   Let $\xi$ be a permutation-invariant state on $H^{\otimes n}$, $H=\mathbb C^d$. Then $\xi$ has a purification in $\operatorname{Sym}^n(K\otimes H)$ with $K\cong H$: there is a unit vector $\Psi$ on $n$ sites $K\otimes H$ (site $s$ carries $(a_s,i_s)$), invariant under every permutation of the sites, with
--   $$\xi_{ij}=\sum_{a}\Psi\big((a_s,i_s)_s\big)\,\overline{\Psi\big((a_s,j_s)_s\big)},$$
--   i.e. $\operatorname{tr}_{K^{\otimes n}}|\Psi\rangle\langle\Psi|=\xi$ under $(K\otimes H)^{\otimes n}\cong K^{\otimes n}\otimes H^{\otimes n}$.
--
--   Differences from the source:
--   - encoding: purification in Sym^n(K ⊗ H) with K ≅ H → unit vector on (Fin d × Fin d)^n, symmetric in the sites, whose partial trace over the K-labels is ξ; reason: the reshuffle (K ⊗ H)^{⊗n} ≅ K^{⊗n} ⊗ H^{⊗n} is written in coordinates; same statement
-- source:
--   arXiv:quant-ph/0602130v4, Lemma II.5, p. 4

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Lemma II.5** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 4). Every permutation-invariant state `ξ` on `(ℂ^d)^{⊗n}` has a purification
`Ψ ∈ Sym^n(K ⊗ H)` with `K ≅ H = ℂ^d`: a unit vector on `n` sites `K ⊗ H` (site label `(k_s, h_s)`), symmetric under
permutations of the sites, whose partial trace over `K^{⊗n}` is `ξ`. -/
theorem lemma_II_5 (d n : ℕ) (ξ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hξ : WildeQIT.IsDensityOperator ξ) (hsym : IsPermInvariant ξ) :
    ∃ Ψ : (Fin n → Fin d × Fin d) → ℂ, ArgmaxDeFinetti.vnorm Ψ = 1 ∧ IsSymVec Ψ ∧
      ∀ i j : Fin n → Fin d,
        ξ i j = ∑ a : Fin n → Fin d, Ψ (fun s => (a s, i s)) * conj (Ψ (fun s => (a s, j s))) := by sorry

end OneHalfDeFinetti
