-- Prove2me | Theorems.hex_cd.hex_d7.Thm_OneHalfDeFinetti_lemma_II_5_prime
-- name    : OneHalfDeFinetti.lemma_II_5_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:44.201808+00:00
-- url     : https://prove2.me/theorems/cdd77f18-15b8-5a81-b054-25e8ffe6a2b0
-- title:
--   Lemma II.5′: symmetric purifications relative to $H_A$
-- statement:
--   Let $H_A=\mathbb C^a$, $H=\mathbb C^d$ and $\xi$ a state on $H_A\otimes H^{\otimes n}$ that is permutation-invariant relative to $H_A$. Then $\xi$ has a purification in $H_A\otimes K_A\otimes\operatorname{Sym}^n(K\otimes H)$ with $K_A\cong H_A$, $K\cong H$: a unit vector $\Psi(b,c,x)$, symmetric under permutations of the $n$ sites $x_s=(y_s,i_s)$, with
--   $$\xi_{(b,i),(b',j)}=\sum_c\sum_y\Psi\big(b,c,(y_s,i_s)_s\big)\overline{\Psi\big(b',c,(y_s,j_s)_s\big)}.$$
--
--   Differences from the source:
--   - reading: H_A an unspecified Hilbert space → H_A = C^a for an arbitrary finite a; reason: the paper works with density operators on finite-dimensional systems throughout and needs K_A ≅ H_A; an infinite-dimensional H_A would need trace-class operators the paper never introduces
--   - encoding: purification in H_A ⊗ K_A ⊗ Sym^n(K ⊗ H) → unit vector on Fin a × Fin a × (Fin d × Fin d)^n, symmetric in the sites, with partial trace over K_A and the K-labels equal to ξ; reason: coordinates of the same space; same statement
-- source:
--   arXiv:quant-ph/0602130v4, Lemma II.5′, p. 6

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

/-- **Lemma II.5′** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 6). Every state `ξ` on `H_A ⊗ (ℂ^d)^{⊗n}` (`H_A = ℂ^a`) that is permutation-invariant
relative to `H_A` has a purification in `H_A ⊗ K_A ⊗ Sym^n(K ⊗ H)` with `K_A ≅ H_A`, `K ≅ H`: a unit vector
`Ψ(b, c, x)` (`b ∈ H_A`, `c ∈ K_A`, `x` the `n` sites `K ⊗ H`) symmetric in the sites, whose partial trace over `K_A`
and `K^{⊗n}` is `ξ`. -/
theorem lemma_II_5_prime (a d n : ℕ)
    (ξ : Matrix (Fin a × (Fin n → Fin d)) (Fin a × (Fin n → Fin d)) ℂ)
    (hξ : WildeQIT.IsDensityOperator ξ) (hsym : IsPermInvariantRel ξ) :
    ∃ Ψ : Fin a × Fin a × (Fin n → Fin d × Fin d) → ℂ, ArgmaxDeFinetti.vnorm Ψ = 1 ∧
      (∀ (π : Equiv.Perm (Fin n)) (b c : Fin a) (x : Fin n → Fin d × Fin d), Ψ (b, c, x ∘ π) = Ψ (b, c, x)) ∧
      ∀ (b b' : Fin a) (i j : Fin n → Fin d),
        ξ (b, i) (b', j) = ∑ c : Fin a, ∑ y : Fin n → Fin d,
          Ψ (b, c, fun s => (y s, i s)) * conj (Ψ (b', c, fun s => (y s, j s))) := by sorry

end OneHalfDeFinetti
