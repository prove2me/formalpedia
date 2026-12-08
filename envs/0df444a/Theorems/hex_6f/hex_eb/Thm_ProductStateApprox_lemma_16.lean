-- Prove2me | Theorems.hex_6f.hex_eb.Thm_ProductStateApprox_lemma_16
-- name    : ProductStateApprox.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:09.404487+00:00
-- url     : https://prove2.me/theorems/6feb4700-5d1a-5b58-a0ff-cf7b7413a475
-- title:
--   Lemma 16 (Informationally complete measurements) — a measurement with $\le d^8$ outcomes and $\|\Lambda^{\otimes k}(\xi)\|_1\ge(18d)^{-k/2}\|\xi\|_1$
-- statement:
--   For every positive integer $d$ there is a measurement $\Lambda$ on $\mathbb C^d$ (a POVM $\{M_x\}$) with at most $d^8$ outcomes such that for every positive integer $k$ and every traceless Hermitian operator $\xi$ on $(\mathbb C^d)^{\otimes k}$,
--   $$\frac1{(18d)^{k/2}}\|\xi\|_1\le\|\Lambda^{\otimes k}(\xi)\|_1 .$$
--   One measurement serves every $k$.
--
--   Differences from the source:
--   - reading: 'every traceless operator ξ' → every traceless Hermitian ξ on (ℂ^d)^{⊗k}; reason: measurement channels are maps on states (Eq. (18), Λ : D(Q) → D(X)) and the distortion is taken on their real span; every use (Theorems 6, 8, 17) applies it to differences of states
--   - encoding: ‖Λ^{⊗k}(ξ)‖₁ → the trace norm of the diagonal matrix Σ_{x⃗} tr((M_{x1} ⊗ ⋯ ⊗ M_{xk}) ξ) |x⃗⟩⟨x⃗|; reason: Eq. (18) applied to each of the k qudits
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 16, p. 17

import Mathlib
import Definitions.hex_a3.hex_18.Def_ProductStateApprox_DeFinetti

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 16 (Informationally complete measurements), Eq. (19), p. 17: for every positive integer
`d` there is a measurement `Λ` on `ℂ^d` (a POVM `M`) with at most `d^8` outcomes such that for
every positive integer `k` and every traceless (Hermitian) operator `ξ` on `(ℂ^d)^{⊗k}`,
`(18d)^{−k/2} ‖ξ‖₁ ≤ ‖Λ^{⊗k}(ξ)‖₁`. One measurement serves every `k`. -/
theorem lemma_16 (d : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, N ≤ d ^ 8 ∧ ∃ M : Fin N → Matrix (Fin d) (Fin d) ℂ, IsPOVM M ∧ HasDistortionBound M := by sorry

end ProductStateApprox
