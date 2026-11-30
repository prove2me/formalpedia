-- Prove2me | Theorems.hex_a7.hex_cd.Thm_CryptologyCity_okamoto_correct
-- name    : CryptologyCity.okamoto_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:25:19.507898+00:00
-- url     : https://prove2.me/theorems/a7cd2beb-c185-420e-8b5f-a1667e5af4ed
-- title:
--   Okamoto identification is perfectly correct
-- statement:
--   Let $g$ generate a group $G$ of order $p \ge 1$ and let $g_2 \in G$. For all $x_1, x_2, r_1, r_2, e \in \mathbb Z_p$, the Okamoto verifier for $X = g^{x_1} g_2^{x_2}$ accepts $(A, e, r_1 + e x_1, r_2 + e x_2)$ with $A = g^{r_1} g_2^{r_2}$.
-- source:
--   Cryptology City, Okamoto identification ⇒ non-trivial canonical identification, https://cryptology.city/Reductions/okamoto-identification-protocol-to-non-trivial-canonical-identification-scheme (perfectly correct). Cryptology City, DLOG ⇒ Okamoto identification, https://cryptology.city/Reductions/prime-order-dlog-to-okamoto-identification-protocol-oka92. Okamoto, CRYPTO 1992, https://doi.org/10.1007/3-540-48071-4_3.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem okamoto_correct {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (g₂ : G) (x₁ x₂ r₁ r₂ e : ZMod p) :
    okamotoAccepts g g₂ (g ^ x₁.val * g₂ ^ x₂.val) (g ^ r₁.val * g₂ ^ r₂.val) e
      (r₁ + e * x₁) (r₂ + e * x₂) = true := by sorry

end CryptologyCity
