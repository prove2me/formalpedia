-- Prove2me | Theorems.hex_4d.hex_c3.Thm_CryptologyCity_pedersen_hiding
-- name    : CryptologyCity.pedersen_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T04:33:16.391396+00:00
-- url     : https://prove2.me/theorems/4dc35beb-9fb3-4ff3-8fe9-7330f69637c1
-- title:
--   Pedersen commitments are perfectly hiding
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. For every $h \in G$ with $h \ne 1$ and all messages $m, m' \in \mathbb Z_p$, the law of $g^m h^r$ for uniform $r \in \mathbb Z_p$ equals the law of $g^{m'} h^r$.
-- source:
--   Cryptology City, DLOG ⇒ Statistically hiding commitment, https://cryptology.city/Reductions/dlog-to-com-ped91 (Statement: perfectly hiding, also for receiver-chosen parameters passing the check h ≠ 1). Pedersen, CRYPTO 1991, https://doi.org/10.1007/3-540-46766-1_9.

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem pedersen_hiding {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (h : G) (hh : h ≠ 1) (m m' : ZMod p) :
    (PMF.uniformOfFintype (ZMod p)).map (fun r => pedersen g h m r) =
      (PMF.uniformOfFintype (ZMod p)).map (fun r => pedersen g h m' r) := by sorry

end CryptologyCity
