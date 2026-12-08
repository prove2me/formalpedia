-- Prove2me | Theorems.hex_73.hex_9f.Thm_ProductStateApprox_theorem_17
-- name    : ProductStateApprox.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:19.964816+00:00
-- url     : https://prove2.me/theorems/739fe00f-f67b-55f0-af86-907886affba1
-- title:
--   Theorem 17 (corrected: the product runs over the qudits of $\vec i$) — quantum de Finetti without symmetry, error $4\ln(d)(18d)^kk^2/t$
-- statement:
--   Let $\rho\in D(Q^{\otimes n})$ with $Q=\mathbb C^d$, $k$ a positive integer, $t$ an integer with $1\le t\le n-k$, and $\Lambda$ a measurement with the properties of Lemma 16 (at most $d^8$ outcomes and $(18d)^{-k'/2}\|\xi\|_1\le\|\Lambda^{\otimes k'}(\xi)\|_1$ for every positive integer $k'$ and traceless Hermitian $\xi$). Then there is an integer $m\le t$ such that, for $\vec i=(i_1,\dots,i_k)$, $\vec j=(j_1,\dots,j_m)$ random disjoint ordered subsets of $[n]$, $\vec x$ the outcomes of $\Lambda^{\otimes m}$ on $Q_{\vec j}$ and $\rho_{\vec j,\vec x}$ the post-measurement state,
--   $$\mathop{\mathbb E}_{\vec j,\vec x}\mathop{\mathbb E}_{\vec i}\big\|\rho^{Q_{i_1}\dots Q_{i_k}}_{\vec j,\vec x}-\rho^{Q_{i_1}}_{\vec j,\vec x}\otimes\dots\otimes\rho^{Q_{i_k}}_{\vec j,\vec x}\big\|_1^2\le\frac{4\ln(d)(18d)^kk^2}{t}.$$
--
--   Differences from the source:
--   - correction: ρ^{Q1}_{j⃗,x⃗} ⊗ ⋯ ⊗ ρ^{Qk}_{j⃗,x⃗} → ρ^{Q_{i1}}_{j⃗,x⃗} ⊗ ⋯ ⊗ ρ^{Q_{ik}}_{j⃗,x⃗}; reason: notation typo: read literally the norm compares an operator on Q_{i⃗} with one on Q1…Qk (possibly measured qudits); the classical Theorem 15 (16) has p^{X_{i1}} ⊗ ⋯ ⊗ p^{X_{ik}} and the application (92), PDF 34, uses ρ^{Q_{i1}} ⊗ … ⊗ ρ^{Q_{ik}}
--   - reading: 'Let Λ be the measurement from Lemma 16' → every POVM with at most d^8 outcomes satisfying (19) for every positive k and traceless Hermitian ξ; reason: Lemma 16 asserts existence without fixing one measurement and the proof uses only these properties; the statement for every such Λ covers the particular one
--   - reading: 'for every integer t ≤ n − k', k → 1 ≤ t ≤ n − k and 0 < k; reason: t = 0 divides by zero; k counts the qudits of the k-partite marginal
--   - encoding: 'random disjoint ordered subsets', E_{x⃗} → uniform over pairs of injective tuples with disjoint ranges; x⃗ weighted by tr(E ρ); outcomes of probability 0 contribute 0; reason: the same expectation
--   - encoding: ρ_{j⃗,x⃗}, the post-measurement state of the unmeasured qudits → √E ρ √E / tr(E ρ) on the whole register, E = (M_{x1} ⊗ ⋯ ⊗ M_{xm})_{Q_{j⃗}} ⊗ I; reason: its marginals on qudits outside j⃗ (all that the statement uses) are those of ρ_{j⃗,x⃗}
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Theorem 17, p. 17

import Mathlib
import Definitions.hex_a3.hex_18.Def_ProductStateApprox_DeFinetti

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Theorem 17, Eq. (20), p. 17 (quantum de Finetti theorem without symmetry): let `ρ` be a state
on `(ℂ^d)^{⊗n}`, `k` a positive integer and `t` an integer with `1 ≤ t ≤ n − k`, and let `Λ` be a
measurement with the properties of Lemma 16 (at most `d^8` outcomes and the distortion bound (19)
for every `k`). Then there is an integer `m ≤ t` such that, for `(i⃗, j⃗)` uniformly random disjoint
ordered tuples of lengths `k` and `m`, `x⃗` the outcomes of `Λ^{⊗m}` on `Q_{j⃗}` and `ρ_{j⃗,x⃗}` the
post-measurement state,
`E_{j⃗,x⃗} E_{i⃗} ‖ρ^{Q_{i_1}…Q_{i_k}}_{j⃗,x⃗} − ρ^{Q_{i_1}}_{j⃗,x⃗} ⊗ ⋯ ⊗ ρ^{Q_{i_k}}_{j⃗,x⃗}‖₁² ≤ 4 ln(d) (18d)^k k² / t`.
(The printed product `ρ^{Q_1}_{j⃗,x⃗} ⊗ ⋯ ⊗ ρ^{Q_k}_{j⃗,x⃗}` is read over the qudits of `i⃗`.) -/
theorem theorem_17 {n d : ℕ} (hd : 0 < d) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hρ : IsState ρ) (k t : ℕ) (hk : 0 < k) (ht : 1 ≤ t) (htk : t ≤ n - k)
    {N : ℕ} (M : Fin N → Matrix (Fin d) (Fin d) ℂ) (hN : N ≤ d ^ 8) (hM : IsPOVM M)
    (hΛ : HasDistortionBound M) :
    ∃ m : ℕ, m ≤ t ∧
      quantumDeFinettiError ρ M k m ≤ 4 * Real.log d * (18 * (d : ℝ)) ^ k * (k : ℝ) ^ 2 / t := by sorry

end ProductStateApprox
