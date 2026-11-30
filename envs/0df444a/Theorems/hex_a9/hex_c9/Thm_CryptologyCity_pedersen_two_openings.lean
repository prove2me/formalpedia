-- Prove2me | Theorems.hex_a9.hex_c9.Thm_CryptologyCity_pedersen_two_openings
-- name    : CryptologyCity.pedersen_two_openings
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T20:28:35.00189+00:00
-- url     : https://prove2.me/theorems/a9c970a7-b9e8-51e4-a258-b39548bc1324
-- title:
--   Two openings of a Pedersen commitment give $\log_g h$
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. Let $h \in G$ and $m, r, m', r' \in \mathbb Z_p$ satisfy $g^m h^r = g^{m'} h^{r'}$ and $(m, r) \ne (m', r')$. Then
--   $$h = g^{(m - m')(r' - r)^{-1}}.$$
-- source:
--   Cryptology City, DLOG ⇒ Statistically hiding commitment, https://cryptology.city/Reductions/dlog-to-com-ped91 (Statement: two openings (m, r) ≠ (m', r') of one c give log_g h = (m − m')(r' − r)^{-1} mod p).

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem pedersen_two_openings {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (h : G) (m r m' r' : ZMod p)
    (heq : pedersen g h m r = pedersen g h m' r') (hne : (m, r) ≠ (m', r')) :
    h = g ^ ((m - m') * (r' - r)⁻¹).val := by sorry

end CryptologyCity
