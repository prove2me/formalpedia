-- Prove2me | Theorems.hex_c4.hex_c5.Thm_DecCosetMoE_claim_1_thm20
-- name    : DecCosetMoE.claim_1_thm20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:03.935986+00:00
-- url     : https://prove2.me/theorems/c4c5ed3b-5787-52f8-b936-be87520e1799
-- title:
--   Claim 1 (proof of Theorem 20): the Coset-UE ciphertext is (I + (−1)^m X^u Z^v)/2^{2n}
-- statement:
--   For every message $m\in\{0,1\}$ and key $k=(u,v)$ of Coset-UE, $\mathrm{Coset\text{-}UE.Enc}(k,m)=\frac1N(I+(-1)^m\Theta_k)$ with $\Theta_k=X^uZ^v$ and $N=2^{2n}$; moreover (eq. (72)) the ciphertext conditioned on any compatible subspace $A$ already equals $\frac1N(I+(-1)^m\Theta_k)$.
--
--   Differences from the source:
--   - generalization: the identity for the ciphertext Coset-UE.Enc(k, m) → also the A-conditioned identity (eq. (72)) as a second clause; reason: eq. (72) is proved inside the claim's proof and implies the printed identity by averaging
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Claim 1 (proof of Theorem 20), p. 64

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Claim 1 (proof of Theorem 20)** (arXiv:2608.18841v2, Claim 1, p. 64, with eq. (72), p. 65).
For every message `m ∈ {0, 1}` and key `k = (u, v) ∈ K` of Coset-UE, the ciphertext state
`Coset-UE.Enc(k, m)` equals `(1/N)(I + (−1)^m Θ_k)` with `Θ_k = X^u Z^v` and `N = 2^{2n}`; moreover
(eq. (72)) the same identity already holds for the ciphertext conditioned on any compatible
subspace `A` (`u ∈ A`, `v ∈ A^⊥`, `dim A = n`). -/
theorem claim_1_thm20 (n : ℕ) (k : CosetKey n) (m : ZMod 2) :
    (cosetUE n).enc k m =
        ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) ∧
      ∀ A ∈ compatible n k.1.1 k.1.2, cosetCipherGiven n k.1.1 k.1.2 m A =
        ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) := by sorry

end DecCosetMoE
