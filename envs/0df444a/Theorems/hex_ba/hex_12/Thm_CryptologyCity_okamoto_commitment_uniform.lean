-- Prove2me | Theorems.hex_ba.hex_12.Thm_CryptologyCity_okamoto_commitment_uniform
-- name    : CryptologyCity.okamoto_commitment_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:25:11.704868+00:00
-- url     : https://prove2.me/theorems/ba1231c2-9d80-47f8-97fd-7eeca2a024bf
-- title:
--   Okamoto commitments are uniform: $\Pr[A = A_0] = 1/p$
-- statement:
--   Let $p$ be prime and let $g$ generate a finite group $G$ of order $p$. For every $g_2 \in G$ and every $A_0 \in G$, the commitment $A = g^{r_1} g_2^{r_2}$ for independent uniform $r_1, r_2 \in \mathbb Z_p$ satisfies $\Pr[A = A_0] = 1/p$.
-- source:
--   Cryptology City, Okamoto identification ⇒ non-trivial canonical identification, https://cryptology.city/Reductions/okamoto-identification-protocol-to-non-trivial-canonical-identification-scheme (non-trivial, since A is uniform already for uniform r₁).

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem okamoto_commitment_uniform {G : Type*} [Group G] [Fintype G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (g₂ a : G) :
    ((PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun r₂ =>
        PMF.pure (g ^ r₁.val * g₂ ^ r₂.val)) a = (p : ℝ≥0∞)⁻¹ := by sorry

end CryptologyCity
