-- Prove2me | Theorems.hex_93.hex_3b.Thm_CryptologyCity_schnorr_hvzk
-- name    : CryptologyCity.schnorr_hvzk
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:17:58.482558+00:00
-- url     : https://prove2.me/theorems/933b8658-1272-56a0-b125-eaca7517b02d
-- title:
--   Schnorr identification is perfectly honest-verifier zero-knowledge
-- statement:
--   Let $g$ generate a group $G$ of order $p \ge 1$, let $C \subseteq \mathbb Z_p$ be nonempty and let $x \in \mathbb Z_p$. The law of the honest transcript $(g^r, e, r + ex)$, for $r \leftarrow \mathbb Z_p$ and $e \leftarrow C$, equals the law of the simulated transcript $(g^z h^{-e}, e, z)$ for $h = g^x$, $z \leftarrow \mathbb Z_p$ and $e \leftarrow C$.
-- source:
--   Cryptology City, DLOG ⇒ Schnorr identification, https://cryptology.city/Reductions/dlog-to-schnorr-signatures-sch91 (Statement: perfectly honest-verifier zero-knowledge). Schnorr, J. Cryptology 1991, https://doi.org/10.1007/BF00196725.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_hvzk {G : Type*} [Group G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p) :
    schnorrHonestTranscript g p C hC x = schnorrSimTranscript g p C hC (g ^ x.val) := by sorry

end CryptologyCity
