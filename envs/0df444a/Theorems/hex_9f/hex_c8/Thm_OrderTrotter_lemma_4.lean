-- Prove2me | Theorems.hex_9f.hex_c8.Thm_OrderTrotter_lemma_4
-- name    : OrderTrotter.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:25.306478+00:00
-- url     : https://prove2.me/theorems/9fc8b914-f7a9-54de-8038-1aa2a397019a
-- title:
--   Lemma 4: the error block at $j$ depends only on $(c_j,\dots,c_{j+p-1})$
-- statement:
--   For the nearest-neighbour chain with Hermitian local terms, every even $p\ge2$, permutations $\pi_1,\pi_2\in S_n$ and $1\le j\le n-p$: if $(c(\pi_1)_j,\dots,c(\pi_1)_{j+p-1})=(c(\pi_2)_j,\dots,c(\pi_2)_{j+p-1})$ then $\tilde A_{p,\pi_1,j}=\tilde A_{p,\pi_2,j}$.
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - encoding: Ã_{p,c,j} = Σ_k Σ_{L∈NC_{p+1}(j,j+k)} γ_{L,c} L with non-unique γ (Eq. (19)) → errBlock: E_{[j,min(j+p,n)]} − E_{[j+1,min(j+p,n)]}, E_W the τ^{p+1} Taylor coefficient at 0 of e^{−iH_Wτ} − (S^(p)_π with gates outside W deleted); reason: the window difference collects exactly the leading-order terms whose term support has smallest label j (route of Eq. (23)); it is the canonical value of the j-summand of (18)
--   - encoding: patterns c ∈ {0,1}^{n−1} labelling S_c (Definition 7) → permutations π ∈ S_n with c = c(π) (pattern π : ℕ → Bool, 1-based, false outside 1..n−1); reason: every c is c(π) for some π; avoids depending on the well-definedness of S_c
--   - reading: error blocks starting at j → 1 ≤ j ≤ n − p; reason: for j > n − p the substring c_j..c_{j+p−1} leaves {1,…,n−1}; the paper restricts to j ≤ n − p (p. 6)
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 4, p. 7

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 4 (arXiv:2610.03672v1, p. 7, Eq. (20)). For the chain with Hermitian local terms, every
even `p ≥ 2`, `π₁, π₂ ∈ S_n` and `1 ≤ j ≤ n − p`: if
`(c(π₁)_j, …, c(π₁)_{j+p−1}) = (c(π₂)_j, …, c(π₂)_{j+p−1})` then the error blocks starting at `j`
coincide, `Ã_{p,π₁,j} = Ã_{p,π₂,j}`. -/
theorem lemma_4 (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (p : ℕ) (hp : Even p)
    (hp2 : 2 ≤ p) (π₁ π₂ : Equiv.Perm (Fin n)) (j : ℕ) (hj : 1 ≤ j) (hjp : j + p ≤ n)
    (hc : ∀ i : Fin p, pattern π₁ (j + i) = pattern π₂ (j + i)) :
    errBlock n h p π₁ j = errBlock n h p π₂ j := by sorry

end OrderTrotter
