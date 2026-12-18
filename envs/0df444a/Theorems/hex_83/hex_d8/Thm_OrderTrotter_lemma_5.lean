-- Prove2me | Theorems.hex_83.hex_d8.Thm_OrderTrotter_lemma_5
-- name    : OrderTrotter.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:42.610825+00:00
-- url     : https://prove2.me/theorems/83d85bee-959d-5e44-8df5-45ec12bec6e2
-- title:
--   Lemma 5: for translation-invariant $H$, blocks at $j$ and $k$ with equal substrings are the same matrix on different qubits
-- statement:
--   Let $H$ be translation-invariant with Hermitian 2-qubit $h$, $p\ge2$ even, $\pi\in S_n$, $c=c(\pi)$, and $1\le j,k\le n-p$ with $(c_j,\dots,c_{j+p-1})=(c_k,\dots,c_{k+p-1})$. Then there is a $(p+2)$-qubit matrix $B$ with $\tilde A_{p,\pi,j}=I^{\otimes(j-1)}\otimes B\otimes I^{\otimes(n-p-j)}$ and $\tilde A_{p,\pi,k}=I^{\otimes(k-1)}\otimes B\otimes I^{\otimes(n-p-k)}$.
--
--   Differences from the source:
--   - encoding: Ã_{p,c,j} = Σ_k Σ_{L∈NC_{p+1}(j,j+k)} γ_{L,c} L with non-unique γ (Eq. (19)) → errBlock: E_{[j,min(j+p,n)]} − E_{[j+1,min(j+p,n)]}, E_W the τ^{p+1} Taylor coefficient at 0 of e^{−iH_Wτ} − (S^(p)_π with gates outside W deleted); reason: the window difference collects exactly the leading-order terms whose term support has smallest label j (route of Eq. (23)); it is the canonical value of the j-summand of (18)
--   - encoding: patterns c ∈ {0,1}^{n−1} labelling S_c (Definition 7) → permutations π ∈ S_n with c = c(π) (pattern π : ℕ → Bool, 1-based, false outside 1..n−1); reason: every c is c(π) for some π; avoids depending on the well-definedness of S_c
--   - encoding: 'the same matrix acting on different qubits' → ∃ B on (ℂ²)^{⊗(p+2)} with both blocks equal to the embeddings of B on qubits j..j+p+1 and k..k+p+1; reason: a block involves H_j..H_{j+p}, acting within these p + 2 qubits
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 5, p. 7

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 5 (arXiv:2610.03672v1, p. 7). For a translation-invariant chain (`H_j = I^{⊗(j−1)} ⊗ h ⊗
I^{⊗(n−j)}`, `h` Hermitian), every even `p ≥ 2`, `π ∈ S_n` and `1 ≤ j, k ≤ n − p` with
`(c_j, …, c_{j+p−1}) = (c_k, …, c_{k+p−1})` (`c = c(π)`), the error blocks `Ã_{p,π,j}` and
`Ã_{p,π,k}` are the same `(p+2)`-qubit matrix `B` acting on qubits `j, …, j+p+1` and
`k, …, k+p+1` respectively. -/
theorem lemma_5 (n : ℕ) (h0 : TwoQubit) (hh : h0.IsHermitian) (p : ℕ) (hp : Even p)
    (hp2 : 2 ≤ p) (π : Equiv.Perm (Fin n)) (j k : ℕ) (hj : 1 ≤ j) (hjp : j + p ≤ n)
    (hk : 1 ≤ k) (hkp : k + p ≤ n) (hc : ∀ i : Fin p, pattern π (j + i) = pattern π (k + i)) :
    ∃ B : QMat (p + 2),
      errBlock n (fun _ => h0) p π j = embed n (p + 2) j B ∧
      errBlock n (fun _ => h0) p π k = embed n (p + 2) k B := by sorry

end OrderTrotter
