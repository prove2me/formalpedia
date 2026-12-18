-- Prove2me | Theorems.hex_b0.hex_18.Thm_DecCosetMoE_remark_4
-- name    : DecCosetMoE.remark_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:38.266426+00:00
-- url     : https://prove2.me/theorems/b0183eba-629d-5a39-b3fd-1267805afef9
-- title:
--   Remark 4 (Theorem 20 with A revealed to B and C)
-- statement:
--   For every $n\ge1$, the bound of Theorem 20, $\frac12+\frac12\sqrt{2^{2n}/((2^{2n}-1)(2^{2n-1}-1))}$, holds also when the subspace $A$ is revealed to $B$ and $C$: every unbounded triplet whose receivers' binary POVMs depend on $(A,u,v)$ wins Decisional-Coset-MOE with at most this probability.
--
--   Differences from the source:
--   - reading: n = n(λ) a polynomial (the experiment samples from A∖{0}, A^⊥∖{0}) → n ≥ 1; reason: for n = 0 the sampling sets are empty and the experiment is undefined; every λ is covered through its n
--   - encoding: arbitrary finite-dimensional Hilbert spaces H_B, H_C → ℂ^{dB}, ℂ^{dC} for arbitrary dB, dC (index types Fin dB, Fin dC); reason: every finite-dimensional space is isomorphic to some ℂ^d; no instance changes
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Remark 4, p. 63

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Remark 4** (arXiv:2608.18841v2, Remark 4, p. 63). The conclusion of Theorem 20 holds even if
`A` is revealed to `B` and `C`: for every `n ≥ 1` and every unbounded triplet whose receivers'
binary POVMs depend on `(A, u, v)`, the winning probability in Decisional-Coset-MOE is at most
`1/2 + (1/2)·√(2^{2n} / ((2^{2n} − 1)(2^{2n−1} − 1)))`. -/
theorem remark_4 (n : ℕ) (hn : 1 ≤ n) (Adv : MoEAdvA n) (hAdv : Adv.Valid) :
    dcmoeWinA Adv ≤ 1 / 2 + epsDCMOE n := by sorry

end DecCosetMoE
