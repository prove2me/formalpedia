-- Prove2me | Theorems.hex_c4.hex_6d.Thm_CryptologyCity_kr00_trapdoor_collision
-- name    : CryptologyCity.kr00_trapdoor_collision
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T20:45:27.32906+00:00
-- url     : https://prove2.me/theorems/c46dc786-5ba5-54ca-8352-f18540a92496
-- title:
--   KR00: $\mathrm{CH}(m'; \mathrm{TCol}(x,m,r,m')) = \mathrm{CH}(m; r)$
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. For every trapdoor $x \in \mathbb Z_p \setminus \{0\}$ and all $m, r, m' \in \mathbb Z_p$, with hash key $h = g^x$ and $\mathrm{TCol}(x, m, r, m') = r + (m - m')x^{-1}$,
--   $$g^{m'} h^{\mathrm{TCol}(x, m, r, m')} = g^m h^r.$$
-- source:
--   Cryptology City, DLOG ⇒ Chameleon hash (Krawczyk–Rabin), https://cryptology.city/Reductions/prime-order-dlog-to-chameleon-hash-function-kr00 (Statement). Correctness: https://cryptology.city/Primitives/chameleon-hash-function#correctness. Krawczyk–Rabin, https://eprint.iacr.org/1998/010.

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem kr00_trapdoor_collision {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (x : ZMod p) (hx : x ≠ 0) (m r m' : ZMod p) :
    pedersen g (g ^ x.val) m' (kr00TCol x m r m') = pedersen g (g ^ x.val) m r := by sorry

end CryptologyCity
